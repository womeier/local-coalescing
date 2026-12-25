(** Top-level correctness specification for the local-coalescing pass.

    This file states the property and connects observable terminal
    behaviors to the two simulation obligations used in the proof.

    It is now discharged.  [coalesce_module_correct_statement], at the
    bottom of this file, is the type of [coalesce_module_correct] in
    toplevel_correct.v verbatim -- hypotheses included, written out in one
    piece.  Reading it is reading what has been proved; nothing has to be
    assembled from the proof files.

    [coalesce_module_correct_spec] is kept as the idealised goal, the
    statement with no hypotheses at all.  The two differ by exactly the two
    hypotheses, each documented where it is defined.

    Design constraints the statement deliberately satisfies:

    - It mentions [coalesce_module], the actual entry point of the pass, and
      nothing else pass-specific.  In particular the rename map [phi], the
      agreement relation [R_phi] / [R_phi_live], the per-frame relation and
      the store relation are all *internal* to the eventual proof and do not
      appear here.  A consumer should not have to know the pass exists beyond
      naming it.

    - It is an equivalence, not a one-way simulation.  [apply_phi] is
      shape-preserving and lockstep, so both directions should be provable,
      and a consumer can then use whichever half it needs.  (Backward
      simulation alone does not yield the forward direction without a
      progress argument, and WasmCert's semantics is not determinate:
      [host_application] is a relation -- see host.v:33.)

    - It is phrased so that it composes with CertiRocq's
      [theories/CodegenWasm/toplevel_theorem.v], whose [LambdaANF_Wasm_related]
      runs the program from [Build_frame [] (f_inst fr)] with
      [AI_basic (BI_call main_function_idx)] after [instantiate].

    The three obligations this statement forces, and where each is discharged:

    1. Type preservation.  [instantiate] carries [module_typing m _ _] as a
       conjunct, so producing an instantiation of [coalesce_module m] requires
       the coalesced module to validate.  Merging two locals of different
       value types onto one slot would break that: the pass drops a *suffix*
       of [modfunc_locals] and never reorders it, so a slot that survives
       keeps its originally declared type.  Slot selection is type-aware and
       [module_supported] accepts only all-i32 locals;
       [module_typing_coalesce] (instantiation.v) is the result.  The
       shortened vector must also still be long enough for every renamed
       index, which is what [slot_bound] is for, and still defaultable,
       which a prefix of a defaultable vector is.

    2. Instantiation preservation.  The pass touches [modfunc_body] and the
       tail of [modfunc_locals], leaving [modfunc_type], globals, elems,
       datas, start and exports alone, so allocation proceeds identically --
       [alloc_module_coalesce], and [coalesce_instantiate] above it
       (instantiation.v).  A coalesced function's activation therefore has
       *fewer* slots than the original's, which is why [code_rel] relates
       two default vectors rather than fixing one.

    3. Call equivalence.  The per-frame, liveness-keyed simulation, in both
       directions: [sim_step_store] and [sim_step_store_bwd], closed under
       [reduce_trans] and glued together by [call_equiv_from_store_rel]
       (toplevel_correct.v).  See the notes on [R_phi_live] in
       coalesce_locals_correct.v for why agreement must be restricted to live
       locals rather than stated for all of them.
*)

From Wasm Require Import datatypes opsem instantiation_spec.
From Stdlib Require Import List.
From Wasmopt Require Import coalesce_locals.

Import ListNotations.

Section TopLevelSpec.

Context `{hfc : host_function_class} `{memory : BlockUpdateMemory} `{ho : host}.

(** A finished thread: a value stack or a trap.  Stated here rather than
    reused from [operations.terminal_form] so that the specification is
    self-contained and says what a consumer wants to read off -- [res] *is* a
    list of values -- rather than "every element satisfies [is_const]". *)
Definition terminal (res : list administrative_instruction) : Prop :=
  (exists rvs, res = v_to_e_list rvs) \/ res = [AI_trap].

(** Only [s_funcs] is omitted: it can contain coalesced function bodies. *)
Definition observe_store (s : store_record) :=
  (s_tables s, s_mems s, s_globals s, s_elems s, s_datas s).

Definition store_visible_eq (s s_opt : store_record) : Prop :=
  s_tables  s = s_tables  s_opt /\
  s_mems    s = s_mems    s_opt /\
  s_globals s = s_globals s_opt /\
  s_elems   s = s_elems   s_opt /\
  s_datas   s = s_datas   s_opt.

Lemma observe_store_eq_iff : forall s t,
  observe_store s = observe_store t <-> store_visible_eq s t.
Proof.
  intros s t. unfold observe_store, store_visible_eq. split.
  - intro H. injection H. intros. repeat split; assumption.
  - intros [Ht [Hm [Hg [He Hd]]]]. now rewrite Ht, Hm, Hg, He, Hd.
Qed.

(** A call returns to its initial frame with a terminal result and a
    specified observation of the final store.

    [res] must be restricted to [terminal] -- a value stack or a trap.
    That is not cosmetic.  Quantified over an arbitrary
    [list administrative_instruction], [res] would range over *intermediate*
    configurations too, and those necessarily differ between the two runs:
    they carry the code being executed inside [AI_frame]/[AI_label], which is
    coalesced on one side and not on the other.  A source run reaching
    [AI_frame m fr [AI_label m [] (to_e_list [local.set 2; local.get 2])]] has
    no counterpart in a store whose code says [local.set 0], so the
    unrestricted statement is unprovable exactly when the pass does something.
    A terminal [res] mentions no locals and no code, which is what lets the
    rename map and the agreement relation stay out of the statement. *)
Definition behavior (s : store_record) (f : frame) (a : funcaddr)
    (vs : list value) (hs hs' : host_state)
    (res : list administrative_instruction) obs : Prop :=
  terminal res /\
  exists s',
    reduce_trans (hs, s, f, v_to_e_list vs ++ [AI_invoke a])
                 (hs', s', f, res) /\
    observe_store s' = obs.

(** The same terminal outcomes are possible on both sides, even when the
    host is nondeterministic. Sharing [obs] constrains the two existential
    stores without requiring equality of their code. *)
Definition call_equiv (s s_opt : store_record) (f f_opt : frame) : Prop :=
  forall a vs hs hs' res obs,
    behavior s f a vs hs hs' res obs <->
    behavior s_opt f_opt a vs hs hs' res obs.

(** Recover the two simulation obligations by choosing the observation
    of the given run's final store. *)
Lemma call_equiv_iff : forall s s_opt f f_opt,
  call_equiv s s_opt f f_opt <->
  forall (a : funcaddr) (vs : list value) (hs hs' : host_state)
         (res : list administrative_instruction),
    terminal res ->
    (forall s',
       reduce_trans (hs, s, f, v_to_e_list vs ++ [AI_invoke a])
                    (hs', s', f, res) ->
       exists s_opt',
         reduce_trans (hs, s_opt, f_opt, v_to_e_list vs ++ [AI_invoke a])
                      (hs', s_opt', f_opt, res) /\
         store_visible_eq s' s_opt')
    /\
    (forall s_opt',
       reduce_trans (hs, s_opt, f_opt, v_to_e_list vs ++ [AI_invoke a])
                    (hs', s_opt', f_opt, res) ->
       exists s',
         reduce_trans (hs, s, f, v_to_e_list vs ++ [AI_invoke a])
                      (hs', s', f, res) /\
         store_visible_eq s' s_opt').
Proof.
  intros s s_opt f f_opt. split.
  - intros H a vs hs hs' res Hterm. split.
    + intros s' Hred.
      destruct (proj1 (H a vs hs hs' res (observe_store s'))
        (conj Hterm (ex_intro _ s' (conj Hred eq_refl))))
        as [_ [t [Hrun Heq]]].
      exists t. split; [exact Hrun |].
      apply observe_store_eq_iff. symmetry. exact Heq.
    + intros t Hred.
      destruct (proj2 (H a vs hs hs' res (observe_store t))
        (conj Hterm (ex_intro _ t (conj Hred eq_refl))))
        as [_ [s' [Hrun Heq]]].
      exists s'. split; [exact Hrun |].
      apply observe_store_eq_iff. exact Heq.
  - intros H a vs hs hs' res obs. split.
    + intros [Hterm [s' [Hred <-]]].
      destruct (proj1 (H a vs hs hs' res Hterm) s' Hred) as [t [Hrun Hvis]].
      split; [exact Hterm |]. exists t. split; [exact Hrun |].
      symmetry. apply observe_store_eq_iff. exact Hvis.
    + intros [Hterm [t [Hred <-]]].
      destruct (proj2 (H a vs hs hs' res Hterm) t Hred) as [s' [Hrun Hvis]].
      split; [exact Hterm |]. exists s'. split; [exact Hrun |].
      apply observe_store_eq_iff. exact Hvis.
Qed.

Lemma store_visible_eq_sym : forall s s',
  store_visible_eq s s' -> store_visible_eq s' s.
Proof.
  intros s s' [Ht [Hm [Hg [He Hd]]]].
  repeat split; symmetry; assumption.
Qed.

(** The goal.  Whenever the source module instantiates, so does the coalesced
    module, and every call into the result behaves identically. *)
Definition coalesce_module_correct_spec : Prop :=
  forall (s : store_record) (m : module) (v_imps : list extern_value)
         (s_end : store_record) (f : frame) (bes : list basic_instruction),
    instantiate s m v_imps (s_end, f, bes) ->
    exists s_end_opt f_opt bes_opt,
      instantiate s (coalesce_module m) v_imps (s_end_opt, f_opt, bes_opt) /\
      call_equiv s_end s_end_opt f f_opt.

(** ── The two hypotheses the theorem carries ─────────────────────────────
    Both are stated here rather than in the proof, so that this file says
    exactly what is established and a consumer has one place to look.
    Neither mentions anything internal to the pass. *)

(** A host call may not look at the code section, nor change it.

    In WasmCert a call to an imported host function is an arbitrary
    *relation* ([host_application], host.v:33) that may return any store at
    all.  Nothing in the semantics stops a host from reading the function
    bodies in the store and behaving differently once a callee's locals have
    been renamed, and no proof about the Wasm side can rule that out.  This
    says it does not: run against two stores that agree on everything but
    their code, a host call has the same outcomes, and leaves each store's
    code alone.

    [s_funcs s1' = s_funcs s1] is the "installs no Wasm code of its own"
    half.  A host that did install code would have to install *related* code
    on both sides to keep the simulation going, which is not something an
    embedder can be asked to promise. *)
Definition host_ignores_code : Prop :=
  (forall hs s1 s2 tf h vcs hs' r s1',
     store_visible_eq s1 s2 ->
     host_application hs s1 tf h vcs hs' (Some (s1', r)) ->
     exists s2', host_application hs s2 tf h vcs hs' (Some (s2', r))
              /\ store_visible_eq s1' s2'
              /\ s_funcs s1' = s_funcs s1
              /\ s_funcs s2' = s_funcs s2)
  /\
  (forall hs s1 s2 tf h vcs hs',
     store_visible_eq s1 s2 ->
     host_application hs s1 tf h vcs hs' None ->
     host_application hs s2 tf h vcs hs' None).

(** Every Wasm function already in the store obeys the nesting restriction
    the pass checks on the code it compiles.

    The store being instantiated into may already hold function instances --
    imports, or earlier instantiations.  Those are the *same* on both sides,
    so the simulation still has to relate each of them to itself, and doing
    that needs the restriction.  The pass only ever sees the module it is
    handed, so it cannot check this, and it has to be assumed.

    It is vacuous when the store holds only host functions, since it
    constrains [FC_func_native] alone -- which is the CertiRocq setting. *)
Definition store_guarded (s : store_record) : Prop :=
  forall addr tf inst code,
    lookup_N (s_funcs s) addr = Some (FC_func_native tf inst code) ->
    bs_guarded (modfunc_body code) = true.

(** ── The statement that is proved ───────────────────────────────────────
    This, verbatim, is the type of [coalesce_module_correct] in
    toplevel_correct.v.  It is written out in one piece rather than layered
    on [coalesce_module_correct_spec], so that everything the theorem
    assumes is visible in the place where it is assumed: the host condition
    in front, the store condition on [s].

    It differs from [coalesce_module_correct_spec] above by exactly those
    two hypotheses, and in nothing else. *)
Definition coalesce_module_correct_statement : Prop :=
  host_ignores_code ->
  forall (s : store_record) (m : module) (v_imps : list extern_value)
         (s_end : store_record) (f : frame) (bes : list basic_instruction),
    store_guarded s ->
    instantiate s m v_imps (s_end, f, bes) ->
    exists s_end_opt f_opt bes_opt,
      instantiate s (coalesce_module m) v_imps (s_end_opt, f_opt, bes_opt) /\
      call_equiv s_end s_end_opt f f_opt.

End TopLevelSpec.
