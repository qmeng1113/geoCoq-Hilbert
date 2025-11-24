Require Export Theorem27.
Require Import micromega.Lia.
Require Export Coq.Lists.List. 

Import ListNotations. 

(* 平面图形 *)

Class graph_f := {
  gr_fun : list Point;
(*   gr_note : length gr_fun <> 0; *)
  gr_Cof : exists f, forall A, In A gr_fun -> 
           Incid_P_F A f;
  gr_noteq : forall n m, n<>m -> n < length gr_fun 
             -> m < length gr_fun ->
            (nth n gr_fun dP) <> (nth m gr_fun dP)
}.


(* 图形 *)
Class graph := {
  g_fun : list Point;
(*   g_note : length g_fun <> 0; *)
  g_noteq : forall n m, n<>m -> 
            n < length g_fun ->
            m < length g_fun ->
            (nth n g_fun dP) <> (nth m g_fun dP)
}.

Print graph_f.

Corollary l_existsf : forall l, exists f, Incid_L_F l f.
Proof.
  intros. pose proof (outline l) as [A].
  apply Theorem2_1 in H as [f[]]. 
  exists f. tauto.
Qed.

Lemma f_exists : forall l C, 
  exists f, Incid_P_F C f /\ Incid_L_F l f.
Proof.
  intros. destruct (classic (Incid C l)).
  - pose proof (l_existsf l) as [f].
    exists f. split; auto.
  - apply Theorem2_1 in H as [f[]].
    exists f. auto.
Qed.
    
Corollary Cof_triv : forall A, Cof A A A A.
Proof.
  intros. pose proof (P_existsl A) as [l].
  pose proof (l_existsf l) as [f].
  exists f; auto.
Qed.

Corollary Cof_1 : forall A B, Cof A A A B.
Proof. 
  intros. destruct (classic(A=B)).
  - subst. apply Cof_triv.
  - apply exists_unColH in H as [C].
    apply Incid_4_1 in H as [f[]].
    exists f; tauto.
Qed.

Lemma gr_Cof' : forall L P,  
  (forall n m, n<>m -> n < length L -> m < length L ->(nth n L dP) <> (nth m L dP)) ->
  ( forall A B C, In A L -> In B L -> In C L -> Cof A B C P) -> 
  (exists f, forall A, In A L -> Incid_P_F A f) -> 
  (exists f, forall A, In A (L++[P]) -> Incid_P_F A f).
Proof.
  intros L P H'. intros. 
  destruct(classic(length L = 0)).
  pose proof (Cof_triv P) as [f1].
  exists f1. intros.
  assert(L=[]). { apply length_zero_iff_nil; auto. }
  rewrite H4 in *. simpl in H3.
  destruct H3. subst A. tauto. destruct H3.
  destruct (classic(length L =1)).
  set (nth 0 L dP) as A.
  pose proof (Cof_1 A P) as [f].
  exists f. intros. 
  apply In_nth with (d:=dP) in H4 as [n[]].
  rewrite app_length in H4. simpl in H4.
  assert(n=0\/n=1) as []. { rewrite H2 in H4. lia. }
  subst n. rewrite app_nth1 in H5; try lia.
  subst A0. tauto. subst n. rewrite <- H2, nth_middle in H5. 
  subst A0. tauto. 
  destruct (classic (exists A B C,
  In A L /\ In B L /\ In C L /\ ~ColH A B C)).
  - destruct H3 as [A[B[C[?[?[]]]]]].
    assert(Cof A B C P). { apply H; auto. }
    destruct H0 as [f]. 
    exists f. intros. apply in_app_or in H8 as [].
    + apply H0. auto.
    + simpl in H8. destruct H8.
      subst A0. destruct H7 as [f1].
      apply Incid_4_1 in H6 as [f2[]].
      assert(f2=f). { apply H8. repeat split; apply H0; auto. }
      assert(f2=f1). { apply H8. tauto. }
      subst f2. subst f1. tauto. destruct H8.
  - assert(length L >1). lia. 
    assert(exists l, forall A, In A L -> Incid A l).
    { set (nth 0 L dP) as A.
      set (nth 1 L dP) as B.
      assert(A<>B). { apply H'; auto. lia. }
      pose proof H5 as H5'. apply Incid_1 in H5 as [l[]].
      exists l. intros. destruct (classic (Incid A0 l)); auto.
      destruct H3. exists A,B,A0. repeat split; auto;
      try apply nth_In; auto. lia. 
      eapply unColH_t; eauto; tauto. }
    destruct H5 as [l]. pose proof (f_exists l P) as [f[]].
    exists f. intros. apply in_app_or in H8 as [].
    + apply H5 in H8. apply H7. auto.
    + destruct H8. subst A. auto. destruct H8.
Qed.


Lemma gr_noteq' : forall L P, 
  (forall n m, n<>m -> n < length L -> m < length L ->(nth n L dP) <> (nth m L dP)) -> 
  (forall Q, In Q L -> P<>Q) -> 
  (forall n m, n<>m -> n < length (L++[P]) -> m < length (L++[P]) ->
  (nth n (L++[P]) dP) <> (nth m (L++[P]) dP)).
Proof.
  intros. rewrite app_length in H2,H3. simpl in H2,H3.
  assert((n=length L \/ n<length L)/\(m=length L \/ m<length L)) as []. { lia. }
  assert(nth (length L) (L ++ [P]) dP = P). { 
  rewrite nth_middle. auto. } 
  destruct H4,H5.
  destruct H1. rewrite H5; auto.
  subst n. rewrite H6. rewrite app_nth1; auto.
  apply H0. apply nth_In; auto.
  subst m. rewrite H6. rewrite app_nth1; auto.
  assert(P<>nth n L dP). { apply H0. apply nth_In; auto. }
  auto. rewrite app_nth1,app_nth1; auto.
Qed.

Lemma gr_noteq'_eq : forall L P, 
  (forall n m, n<>m -> n < length (L++[P]) -> m < length (L++[P]) ->
  (nth n (L++[P]) dP) <> (nth m (L++[P]) dP)) ->
  (forall Q, In Q L -> P<>Q).
Proof.
  intros. replace P with (nth (length L) (L++[P]) dP).
  2: apply nth_middle.
  apply In_nth with (d:=dP) in H0 as [n[]].
  rewrite <- H1. 
  replace (nth n L dP) with (nth n (L++[P]) dP).
  apply H; try rewrite last_length; lia.
  apply app_nth1. auto.
Qed.


Lemma lt_or: forall n m, n < S m -> n < m \/ n = m.
Proof. lia. Qed.

Lemma gr_CongH : forall L L' P P', length L = length L' ->
  (forall n m, n<>m -> n < length L -> m < length L -> 
   CongH (nth n L dP) (nth m L dP)(nth n L' dP) (nth m L' dP)) -> 
  (forall m, m < length L -> CongH (nth m L dP) P (nth m L' dP) P') -> 
  (forall n m, n<>m -> n < length (L++[P]) -> m < length (L++[P]) ->
  CongH (nth n (L++[P]) dP) (nth m (L++[P]) dP)(nth n (L'++[P']) dP) (nth m (L'++[P']) dP)).
Proof.
  intros. rewrite last_length in H4,H3.
  apply lt_or in H3,H4. destruct H3,H4.
  - repeat rewrite app_nth1; auto; rewrite <- H; auto.
  - rewrite app_nth1,H4,nth_middle,app_nth1,H,nth_middle; 
    auto; rewrite <- H; auto.
  - rewrite H3,nth_middle,app_nth1,H,nth_middle,app_nth1; auto. 
    apply CongH_1_1; auto. rewrite <- H; auto.
  - destruct H2. rewrite H4. auto.
Qed.

Lemma gr_CongH_eq : forall L L' P P', length L = length L' ->
  (forall n m, n<>m -> n < length (L++[P]) -> m < length (L++[P]) ->
  CongH (nth n (L++[P]) dP) (nth m (L++[P]) dP)
  (nth n (L'++[P']) dP) (nth m (L'++[P']) dP)) -> 
  forall m, m < length L -> CongH (nth m L dP) P (nth m L' dP) P'.
Proof.
  intros. replace P with (nth (length L) (L++[P]) dP).
  2: apply nth_middle.
  replace P' with (nth (length L) (L'++[P']) dP).
  2: rewrite H; apply nth_middle.
  replace (nth m L dP) with (nth m (L++[P]) dP).
  replace (nth m L' dP) with (nth m (L'++[P']) dP).
  apply H0; try rewrite last_length; lia.
  rewrite app_nth1; auto. rewrite <- H. auto.
  rewrite app_nth1; auto.
Qed. 



Definition add_graph (x:graph_f) (P:Point) 
  (H: forall A B C, In A (@gr_fun x) -> In B (@gr_fun x) -> In C (@gr_fun x) -> Cof A B C P) 
  (H1: forall Q, In Q (@gr_fun x) -> P<>Q) : graph_f := 
  Build_graph_f ((@gr_fun x) ++ [P]) (gr_Cof' (@gr_fun x) P (@gr_noteq x) H (@gr_Cof x))
  (gr_noteq' (@gr_fun x) P (@gr_noteq x) H1).

(* Definition add_graph  *)

Definition CongH_L x y : Prop := 
  length x = length y /\ 
  ( forall m1 m2 , m1<>m2 -> m1 < length x -> m2 < length x ->
  CongH (nth m1 x dP) (nth m2 x dP) (nth m1 y dP) (nth m2 y dP)) /\ 
  (forall m0 m1 m2 , m0 < length x -> m1 < length x -> m2 < length x -> 
  ~ ColH  (nth m0 x dP) (nth m1 x dP) (nth m2 x dP) ->
  CongaH (nth m0 x dP) (nth m1 x dP) (nth m2 x dP)
  (nth m0 y dP) (nth m1 y dP) (nth m2 y dP)). 

(* 两个平面图形合同 *)
Definition CongH_gf x y: Prop := 
   CongH_L (@gr_fun x) (@gr_fun y).

(* 两个图形合同 *)
Definition CongH_g x y: Prop := 
   CongH_L (@g_fun x) (@g_fun y).

Lemma CongH_3_exists' : forall A B C A' B' ,
  BetH A B C -> A'<>B' -> CongH A B A' B' ->
  exists C', BetH A' B' C' /\
  CongH A C A' C' /\ CongH B C B' C'.
Proof.
  intros. pose proof H.
  apply BetH_diff_P in H as [H'[]].
  destruct (CongH_only A C A' B') as [C'[[]]]; auto.
  assert(A'<>C'). { destruct H4. auto. }
  apply (CongH_3_exists A B C A' C') in H2; auto.
  destruct H2 as [B''[?[]]].
  assert(CongH A' B'' A' B'). {
  apply (CongH_2_exc A B); auto.
  apply BetH_diff12 in H2; auto. }
  assert(B''=B').
  { apply (CongH_Ips_P A' B'' B'); eauto.
  apply BetH_Ipsilateral in H2.
  apply exc_Ipsilateral_P in H2.
  apply exc_Ipsilateral_P in H4.
  eapply Common_Ipsilateral_P; eauto. }
  subst. exists C'. tauto.
Qed.

Lemma CongH_3_exists_Ips : forall A B C A' B' , 
  Ipsilateral_P B C A -> B<>C -> A'<>B' ->
  CongH A B A' B' -> 
  exists C', Ipsilateral_P B' C' A' /\ 
  CongH A C A' C' /\ CongH B C B' C' /\ C'<>B'.
Proof.
  intros. pose proof H.
  apply Ipsilateral_P_B in H3 as []; auto.
  - apply (CongH_3_exists A C B) in H1; auto.
    destruct H1 as [C'[?[]]]. exists C'.
    pose proof H1 as H1'.
    apply BetH_Ipsilateral in H1.
    apply BetH_diff23 in H1'.
    apply CongH_1_1 in H5. tauto.
    apply BetH_1_3; auto.
  - apply (CongH_3_exists' A B C) in H1; auto.
    destruct H1 as [C'[?[]]]. exists C'. 
    pose proof H1 as H1'.
    apply BetH_Ipsilateral,exc_Ipsilateral_P in H1.
    apply BetH_1_3,BetH_diff12 in H1'.
    tauto. apply BetH_1_3. auto. 
Qed.

Corollary Theorem20_seg'' : forall A B C A' B' C', 
  B<>C -> Ipsilateral_P B' C' A' -> Ipsilateral_P B C A
  -> CongH A C A' C' -> CongH A B A' B'
  -> CongH B C B' C'.
Proof.
  intros. apply Ipsilateral_P_B in H1 as []; auto.
  - apply exc_Ipsilateral_P in H0.
    apply BetH_1_3 in H1.
    apply (Theorem20_seg A C B) in H0; auto.
    apply CongH_1_1.
    eapply CongH_BetH; eauto.
  - apply BetH_1_3 in H1.
    apply (Theorem20_seg A B C) in H0; auto.
    eapply CongH_BetH; eauto.
Qed.



Lemma Incid_diff_P : forall A B C l, A<>B -> ColH A B C ->
   Incid A l -> Incid B l -> Incid C l.
Proof.
  intros. destruct H0 as [l0].
  apply (line_eq A B l l0) in H; try tauto.
  subst l; tauto.
Qed.
  

(* Lemma L1_T28'' : forall x y P, CongH_gf x y -> 
  (forall A B C, In A (@gr_fun x) -> In B (@gr_fun x) ->
  In C (@gr_fun x) -> Cof A B C P) ->
  (forall Q, In Q (@gr_fun x) -> P<>Q) -> 
  (exists A B, In A (@gr_fun x) /\ In B (@gr_fun x) 
  /\ A<>B /\ Ipsilateral_P B P A ) ->
  ~ (exists A B C,
  In A (@gr_fun x) /\ In B (@gr_fun x) /\ In C (@gr_fun x) /\
   ~ ColH A B C) ->
  exists P', (exists f, forall A', In A' ((@gr_fun y)++[P']) -> Incid_P_F A' f) /\
  (forall n m, n<>m -> n<length ((@gr_fun y)++[P']) -> m < length ((@gr_fun y)++[P'])-> 
  nth n ((@gr_fun y)++[P']) dP <> nth m ((@gr_fun y)++[P']) dP) /\ 
  CongH_L ((@gr_fun x)++[P]) ((@gr_fun y)++[P']).
Proof.
  intros x y P H H0 H1 H2 Hex.
  destruct H as [H[]].
  set (length (@gr_fun x)) as n.
  destruct H2 as [A [B[?[?[]]]]].
  assert (P<>A /\ P<>B) as []. { eauto. } 
  pose proof H2 as H2'. pose proof H5 as H5'.
  apply In_nth with (d:=dP) in H2' as [m1[]].
  apply In_nth with (d:=dP) in H5' as [m2[]].
  set (nth m1 (@gr_fun y) dP) as A'.
  set (nth m2 (@gr_fun y) dP) as B'.
  assert(m1<>m2). { IST. }
  assert(A'<>B'). {
  apply gr_noteq; auto; rewrite <- H ; auto.  }
  assert(CongH A B A' B'). { rewrite <- H11.
  rewrite <- H13. apply H3; auto. }
  pose proof H15 as H15'. 
  apply (CongH_3_exists_Ips A B P) in H15; auto.
  destruct H15 as [P'[?[?[H18 H18']]]]. 
  assert(B'<>P'). { auto. }
  assert(ColH A' B' P') as H7'. { 
  destruct H15 as [?[?[]]]. ColH_P. }
  exists P'. split.
  - eapply gr_Cof'; eauto.  
    apply gr_noteq. intros.
    pose proof (@gr_Cof y) as [f].
    exists f. apply H23 in H21,H22,H20.
    repeat split; auto.
    apply (ColH_F A' B'); auto; apply H23; apply nth_In;
    rewrite <- H; auto. apply gr_Cof.
  - split; intros.
    assert (forall Q', In Q' (@gr_fun y) -> P' <> Q'). {
    intros. intro. subst P'.
    pose proof H23.
    apply In_nth with (d:=dP) in H23 as [m0[]].
    set (nth m0 (@gr_fun x) dP) as Q. 
    assert(Q'<>A'). { destruct H15. tauto. }
    assert(m1<>m0 /\ m2<>m0) as []. 
    { split; IST. }
    pose proof H27 as H27'.
    pose proof H28 as H28'.
    assert(m0<length (@gr_fun x)) as H'.
    { rewrite H; auto. }
    apply H3 in H27, H28; auto.
    assert(A<>Q/\B<>Q) as []. { 
    split; try rewrite<- H11; try rewrite <- H13;
    apply gr_noteq; eauto. }
    assert(Ipsilateral_P B Q A).
    { apply CongH_1_1 in H27,H16. 
      apply (Cong_Ips B' Q' A'); auto;
      try repeat split; auto;
      apply CongH_symmetry; auto; try tauto;
      rewrite <- H25;
      try (rewrite <- H13); try (rewrite <- H11); 
      auto; try tauto. }
      assert(P=Q). { apply (CongH_Ips_P A P Q).
      apply CongH_2 with (E := A')(F:=Q'); auto.
      rewrite <- H25; rewrite <- H11; auto.
      apply Common_Ipsilateral_P with (P:=B);
      apply exc_Ipsilateral_P; auto. }
      assert(P<>Q). { apply H1; 
      apply nth_In; auto. } tauto. }
      apply gr_noteq'; auto. apply gr_noteq.
      split. rewrite last_length,last_length. auto.
      assert(nth (length (@gr_fun x)) ((@gr_fun x)++[P]) dP = P ) as H21.
      { apply nth_middle. }
      assert(nth (length (@gr_fun x)) ((@gr_fun y)++[P']) dP = P' ) as H21'.
      { rewrite H. apply nth_middle. }
      assert(forall m0 m3, m0 <> m3 ->
      m0 < length ((@gr_fun x) ++ [P]) ->
      m3 < length ((@gr_fun x) ++ [P]) ->
      CongH (nth m0 ((@gr_fun x) ++ [P]) dP) 
            (nth m3 ((@gr_fun x) ++ [P]) dP)
            (nth m0 ((@gr_fun y) ++ [P']) dP) 
            (nth m3 ((@gr_fun y) ++ [P']) dP)).
      intros. 
      assert(forall m, m<n -> 
      CongH (nth m (@gr_fun x) dP) P (nth m (@gr_fun y) dP) P').
      { intros. set (nth m (@gr_fun x) dP) as C. 
        set (nth m (@gr_fun y) dP) as C'.
        assert(ColH A B C). { destruct (classic (ColH A B C)); auto.
        destruct Hex. exists A, B, C. repeat split; auto.
        apply nth_In; auto. }
      destruct (classic (m=m1)). 
      assert(A=C /\ A'=C') as []. { subst m. 
      split; try rewrite <- H11; auto. }
      rewrite <- H27. rewrite <- H28; auto. 
      destruct (classic (m=m2)). 
      assert(B=C /\ B'=C') as []. { subst m. 
      split; try rewrite <- H13; auto. }
      rewrite <- H28. rewrite <- H29; auto.
      assert(ColH A C P). {
      apply ColH_com with (B:=B); auto. 
      destruct H7 as [?[?[]]]. ColH_P. }
      assert(A<>C) as HAC. { rewrite <- H11.
      apply gr_noteq; auto. }
      assert(B<>C) as HBC. { rewrite <- H13.
      apply gr_noteq; auto. }
      pose proof H26 as H26'. 
      pose proof H27 as H27'. 
      apply H3 in H26; auto.
      apply H3 in H27; auto.
      apply Is_He_P in H28 as []; auto.
      pose proof (Common_Ipsilateral_P C B P A H28 H7).
      assert(Ipsilateral_P C' B' A'). {
      apply (Cong_Ips C B A); auto; try apply gr_noteq; 
      try rewrite <- H; auto.
      rewrite <- H13. auto.
      rewrite <- H11; auto.
      apply CongH_1_1; auto. }
      apply exc_Ipsilateral_P in H15.
      pose proof (Common_Ipsilateral_P C' P' B' A' H30 H15).
      apply CongH_1_1.
      apply (Theorem20_seg'' A P C A');
      try apply exc_Ipsilateral_P; auto.
      apply H1. apply nth_In; auto.
      rewrite <- H11. apply CongH_1_1; auto.
      red in H28. apply exc_Ipsilateral_P in H7.
      pose proof (BetH_Ipsilateral_P'' C A P B H28 H7).
      assert(BetH C' A' B').
      { apply (Cong_bet C A B); auto; try apply gr_noteq; 
        try rewrite <- H; auto.
        rewrite <- H11; auto.
        rewrite <- H13; auto. }
      pose proof (BetH_Ipsilateral_P'' C' A' B' 
      P' H30 H15).
      apply (CongH_3_eq C A P C' A' P'); auto.
      rewrite <- H11; auto. }
      rewrite last_length in H22,H23. 
      apply lt_or in H22,H23.
      destruct H22,H23. rewrite app_nth1,app_nth1,app_nth1,app_nth1;
      try rewrite <- H; auto.
      rewrite H23, H21, H21'. rewrite app_nth1,app_nth1; try rewrite <- H; auto.
      rewrite H22, H21, H21'. rewrite app_nth1,app_nth1; try rewrite <- H; auto.
      apply CongH_1_1; auto.
      destruct H20. rewrite H23; auto.
      split; auto. intros. pose proof H25 as H25'.
      apply not_ColH in H25'. destruct H25. 
      assert(forall A B C, In A (@gr_fun x) -> In B (@gr_fun x) -> 
      In C (@gr_fun x) -> ColH A B C).
      { intros. apply not_not. intro. destruct Hex. exists A0,B0,C. auto. }
      assert(forall A B, In A (@gr_fun x) -> In B (@gr_fun x) -> ColH A B P).
      { intros. assert(ColH A B A0 /\ ColH A B B0).
        { split; apply H25; auto. }
        pose proof H6 as H6'. apply Incid_1 in H6 as [l[]].
        exists l. repeat split; apply (Incid_diff_P A B); try tauto.
        destruct H7 as [?[?[]]]. ColH_P. }
      assert (forall m0 m1 m2, m0 < length (@gr_fun x) -> m1 < length (@gr_fun x)
      -> m2 = length (@gr_fun x) -> ColH (nth m0 ((@gr_fun x) ++ [P]) dP) 
      (nth m1 ((@gr_fun x) ++ [P]) dP) (nth m2 ((@gr_fun x) ++ [P]) dP) ).
      { intros. rewrite H29, H21,app_nth1,app_nth1; auto. apply H26;
        apply nth_In; auto. }
      rewrite last_length in H22,H23,H24.
      apply lt_or in H22,H23,H24. destruct H22,H23,H24.
      repeat rewrite app_nth1; auto. apply H25; apply nth_In; auto.
      apply H27; auto.
      apply (H27 m0 m4) in H23; auto. ColH_P.
      subst m3. subst m4. tauto.
      apply (H27 m3 m4) in H22; auto. ColH_P.
      subst m0. subst m4. tauto.
      subst m0. subst m3. tauto.
      subst m0. subst m4. tauto.
Qed.
 *)
Ltac spliter := repeat match goal with
                       | H:?X1 /\ ?X2 |- _ => induction H
                       end.

Lemma BetH_Ipsilateral_P' : forall A B C A', 
  BetH A B C -> Ipsilateral_P A A' B -> BetH A' B C.
Proof.
  intros. apply Ipsilateral_P_SA in H0.
  destruct H0.
  - apply lem2_1_T5 with A; auto.
  - destruct H0.
    + apply (lem1_T5 A' A B C); auto.
    + subst; auto.
Qed. 

Lemma BetH_Ipsilateral_P'' : forall A B C C', 
  BetH A B C -> Ipsilateral_P C C' B -> BetH A B C'.
Proof.
  intros. apply BetH_1_3 in H.
  apply BetH_1_3. 
  eapply BetH_Ipsilateral_P'; eauto.
Qed.
Lemma CongH_colh : forall A B C P A' B' C' P', P<>C -> B<>P 
  -> B'<>P' -> A<>C -> B<>C -> A'<>C' -> B'<>C' 
  -> Ipsilateral_P B P A -> Ipsilateral_P B' P' A' 
  -> ColH A B C 
  -> CongH C A C' A' -> CongH C B C' B'
  -> CongH A B A' B' -> CongH A P A' P' -> CongH B P B' P' 
  -> CongH C P C' P'.
Proof.
  intros A B C P A' B' C' P' Hneq. intros. 
  pose proof H5. red in H13. spliter. clear H16.
  assert(ColH A C P). {
  apply ColH_com with (B:=B); auto. ColH_P. }
  pose proof H15 as H15'.
  pose proof H16 as H14'. 
  apply Is_He_P in H16 as []; auto.
  -  pose proof (Common_Ipsilateral_P C B P A H16 H5).
     assert(Ipsilateral_P C' B' A'). {
     apply (Cong_Ips C B A); auto.
     red in H6. tauto. apply CongH_1_1; auto. }
     apply exc_Ipsilateral_P in H6.
      pose proof (Common_Ipsilateral_P C' P' B' A' H18 H6).
      apply CongH_1_1.
      apply (Theorem20_seg'' A P C A');
      try apply exc_Ipsilateral_P; auto.
      apply CongH_1_1; auto.
  - red in H16. apply exc_Ipsilateral_P in H5.
     pose proof (BetH_Ipsilateral_P'' C A P B H16 H5).
     assert(BetH C' A' B').
     { apply (Cong_bet C A B); auto. }
     pose proof (BetH_Ipsilateral_P'' C' A' B' P' H18 H6).
     apply (CongH_3 C A P C' A' P'); auto.
Qed. 


Lemma CongH_col : forall A B C P A' B' C' P', ~ ColH A B C -> diff_th A' B' C' 
  -> CongH A B A' B' 
  -> CongH A C A' C' -> CongH B C B' C' 
  -> ColH A B P -> A<>P -> B<>P -> A'<>P' -> B'<>P'
  -> CongH A P A' P' -> CongH B P B' P'
  -> CongH C P C' P'.
Proof.
  intros. 
  pose proof H as H'. assert(~ColH A' B' C'). 
  apply (Cong_uncolh A B C); auto. red in H0.
  apply not_ColH in H. 
  assert(ColH A' B' P'). {
  apply (Cong_colh A B P); auto; repeat split; auto; tauto. }
  apply (Theorem12 A C P A'); try tauto.
  apply (ColH_n_ColH A B C) in H4 as []; auto.
  n_ColH_P. intro. 
  apply (ColH_com A' P' C' B') in H7; try ColH_P.
  apply H11. ColH_P. apply Is_He_P in H4 as []; auto; try tauto.
  - pose proof H4. apply (Cong_Ips B P A B' P' A') in H13; auto; 
    try apply CongH_1_1; auto. 
    apply (CongH_4_CongaH3) with (C:=B)(C':=B'); auto; try n_ColH_P.
    apply Theorem18; try n_ColH_P; try apply CongH_1_1; auto. 
    repeat split; auto. destruct H0; auto.
  - red in H4. pose proof H4. apply (Cong_bet B A P B' A' P') in H4; auto; 
    try apply CongH_1_1; auto. 
    apply (Theorem14 B) with (A':=B'); auto; try n_ColH_P.
    apply Theorem18; auto; try n_ColH_P; try apply CongH_1_1; auto.
    repeat split; auto. destruct H0; auto.
Qed.

Lemma only_thPoint : forall A B C A' B' C' P', B<>C -> diff_th A' B' C'
  -> B'<>P' -> A'<>P' -> Ipsilateral_P B C A
  -> CongH A B A' B' -> CongH A C A' C' -> CongH B C B' C' 
  -> CongH A C A' P' -> CongH B C B' P'
  -> C' = P'.
Proof.
  intros. destruct H0 as [?[]]. 
  assert(Ipsilateral_P B' C' A' /\ Ipsilateral_P B' P' A') as [].
  { split; apply (Cong_Ips B C A); auto; try apply CongH_1_1; auto. }
  assert(A<>C). { red in H3. IST. }
  apply (CongH_only A C) in H0 as [Q[]]; auto.
  assert(Q=C'). { apply H14; split; auto. apply exc_Ipsilateral_P; auto. }
  rewrite <- H15. apply H14; split; auto. apply exc_Ipsilateral_P; auto.
Qed.

Lemma CongH_L_eq : forall l1 l2 P P', CongH_L l1 l2
  -> (forall n m, n<>m -> n<length l2 -> m <length l2 -> (nth n l2 dP) <> (nth m l2 dP))
  -> (forall Q : Point, In Q l2 -> P' <> Q)
  -> (forall n, n<length l1 -> CongH (nth n l1 dP) P (nth n l2 dP) P')
  -> CongH_L (l1++[P])(l2++[P']).
Proof.
  intros. destruct H as [?[]].
  assert(length (l1 ++ [P]) = length (l2 ++ [P'])) as H'.
  { rewrite last_length,last_length,H. auto. }
  split; auto.
  assert(forall m1 m2, m1 <> m2 ->
  m1 < length (l1 ++ [P]) ->
  m2 < length (l1 ++ [P]) ->
  CongH (nth m1 (l1 ++ [P]) dP) (nth m2 (l1 ++ [P]) dP) 
  (nth m1 (l2 ++ [P']) dP)(nth m2 (l2 ++ [P']) dP)).
  { intros. apply gr_CongH; auto. }
  split; auto. intros. pose proof H9.
  apply not_ColH in H9.
  apply Theorem18; try apply H5; auto; try IST.
  n_ColH_P. apply (Cong_uncolh (nth m0 (l1 ++ [P]) dP)
  (nth m2 (l1 ++ [P]) dP) (nth m1 (l1 ++ [P]) dP)); 
  try apply H5; auto; try IST.
  assert(forall n m, n<>m -> n<length (l2++[P']) -> m <length (l2++[P'])
  -> (nth n (l2++[P']) dP) <> (nth m (l2++[P']) dP)).
  { apply gr_noteq'; auto. } 
  repeat split; apply H11; auto; try IST; rewrite <- H'; auto. n_ColH_P.
Qed. 

Lemma L1_aux : forall L1 L2 P, CongH_L L1 L2 
  -> (forall n m, n<>m -> 
       n < length L1 -> m < length L1 ->
       (nth n L1 dP) <> (nth m L1 dP)) 
  -> (forall n m, n<>m -> 
       n < length L2 -> m < length L2 ->
       (nth n L2 dP) <> (nth m L2 dP)) 
  -> (forall Q, In Q L1 -> P<>Q)
  -> (exists A B, In A L1 /\ In B L1 /\ A<>B /\ Ipsilateral_P B P A)
  ->  exists! P', (forall n m, n<>m -> n<length (L2++[P']) 
     -> m < length (L2++[P'])
     -> nth n (L2++[P']) dP <> nth m (L2++[P']) dP) 
     /\ CongH_L (L1++[P]) (L2++[P']).
Proof.
  intros L1 L2 P H Hn Hn' H0 H1. 
  destruct H1 as [A[B[?[?[]]]]].
  pose proof H1 as H1'. pose proof H2 as H2'.
  apply In_nth with (d:=dP) in H1,H2.
  destruct H1 as [n0[]]. destruct H2 as [n1[]].
  set (nth n0 L2 dP) as A'. 
  set (nth n1 L2 dP) as B'.
  assert(P<>A /\ P<>B) as []. { split; apply H0; auto. }
  destruct H as [?[]].
  assert(A'<>B'). { apply Hn'; try rewrite <- H; auto. IST. }
  assert(CongH A B A' B'). { rewrite <- H5, <- H6. apply H9; auto. IST. } 
  destruct (CongH_3_exists_Ips A B P A' B') as [P']; auto. spliter. 
  assert(forall Q', In Q' L2 -> P'<>Q').
  { intros. intro. subst Q'.
    pose proof H17.
    apply In_nth with (d:=dP) in H18 as [m0[]].
    rewrite <- H in H18.
    set (nth m0 L1 dP) as Q.
    assert(P'<>A').
    { red in H13. tauto. }
    assert(Q<>A /\ Q<>B) as [].
    { rewrite <- H5. rewrite <- H6.
      split; apply Hn; auto; IST. } 
    assert(P=Q). { apply (only_thPoint A' B' P' A B); auto; 
    try (apply CongH_symmetry; auto).
    repeat split; auto. 
    rewrite <- H5,<- H19. apply H9; auto. IST.
    rewrite <- H6,<- H19. apply H9; auto. IST. }
    assert(P<>Q). { apply H0; apply nth_In; auto. } tauto. } 
    assert(forall m, m < length L1 ->
    CongH (nth m L1 dP) P (nth m L2 dP) P').
    { intros. destruct (classic (m=n0)).
      subst m. rewrite H5. auto.
      destruct (classic (m=n1)).
      subst m. rewrite H6. auto.
      set (nth m L1 dP) as C. 
      set (nth m L2 dP) as C'.
      assert(CongH C A C' A' /\ CongH C B C' B') as [].
      { split; try rewrite <- H6; try rewrite <- H5; apply H9; auto. }
      assert(P<>C). { apply H0. apply nth_In with (d:=dP); auto. }
      assert(A'<>P'). { red in H13. IST. }
      destruct (classic (ColH A B C)). 
      apply (CongH_colh A B C P A' B'); auto;
      try apply Hn'; try rewrite <- H; auto.
      rewrite <- H5. apply Hn; auto.
      rewrite <- H6. apply Hn; auto.
      apply (CongH_col A B C P A' B'); auto.
      repeat split; auto; apply Hn'; auto; rewrite <- H; auto.
      rewrite <- H5. apply H9; auto. rewrite <- H6. apply H9; auto.
      destruct H4 as [?[?[]]]. ColH_P. }
    exists P'. split; intros.
    (* 存在性 *)
    - split. 
      + apply gr_noteq'; auto.
      + apply CongH_L_eq; auto. red; auto.
    - (* 唯一性 *)
      destruct H19,H20,H21.
      assert(forall m,
      m < length L2 ->
      x' <> nth m L2 dP).
      { intros. apply gr_noteq'_eq with L2; auto. apply nth_In; auto. } 
      assert(forall m,
      m < length L1 -> CongH (nth m L1 dP) P (nth m L2 dP) x').
      { apply gr_CongH_eq; auto. }
      apply (only_thPoint A B P A' B'); auto; 
      try rewrite <- H6; try rewrite <-H5; try apply H24; auto. 
      repeat split; auto. red in H13. IST.
      assert(x'<>B'). { apply H23; auto. rewrite <- H; auto. } auto.
      assert(x'<>A'). { apply H23; auto. rewrite <- H; auto. } auto.
Qed.

Lemma lem_L1 : forall L1 L2 P, CongH_L L1 L2 
  -> (forall n m, n<>m -> 
       n < length L1 -> m < length L1 ->
       (nth n L1 dP) <> (nth m L1 dP)) 
  -> (forall n m, n<>m -> 
       n < length L2 -> m < length L2 ->
       (nth n L2 dP) <> (nth m L2 dP)) 
  -> (forall Q, In Q L1 -> P<>Q)
  -> (exists A B, In A L1 /\ In B L1 /\ A<>B /\ ColH A B P)
  ->  exists! P', (forall n m, n<>m -> n<length (L2++[P']) 
     -> m < length (L2++[P'])
     -> nth n (L2++[P']) dP <> nth m (L2++[P']) dP) 
     /\ CongH_L (L1++[P]) (L2++[P']).
Proof.
  intros.  
  destruct H3 as [A[B[?[?[]]]]].
  assert(P<>A /\ P<>B) as [].
  { split; apply H2; auto. }
  apply Is_He_P in H6 as []; auto.
  - eapply L1_aux; auto.
    exists A,B. tauto.
  - apply BetH_Ipsilateral in H6. 
    eapply L1_aux; auto.
    exists B,A.
    assert(B<>A). auto. 
    apply exc_Ipsilateral_P in H6. tauto.
Qed.

(* Lemma lem_L1_T28 : forall x y P, CongH_gf x y -> 
  (forall Q, In Q (@gr_fun x) -> P<>Q) -> 
  (exists A B, In A (@gr_fun x) /\ In B (@gr_fun x) 
  /\ A<>B /\ Ipsilateral_P B P A ) ->
  exists! P', (exists f, forall A', In A' ((@gr_fun y)++[P']) -> Incid_P_F A' f) /\
  (forall n m, n<>m -> n<length ((@gr_fun y)++[P']) -> m < length ((@gr_fun y)++[P'])-> 
  nth n ((@gr_fun y)++[P']) dP <> nth m ((@gr_fun y)++[P']) dP) /\ 
  CongH_L ((@gr_fun x)++[P]) ((@gr_fun y)++[P']).
Proof.
  intros x y P H H1 H2.
  pose proof H as Heq. destruct H as [H[]].
  destruct H2 as [A [B[?[?[]]]]].
  assert (P<>A /\ P<>B) as []. { eauto. } 
  pose proof H2 as H2'. pose proof H4 as H5'.
  apply In_nth with (d:=dP) in H2' as [m1[]].
  apply In_nth with (d:=dP) in H5' as [m2[]].
  set (nth m1 (@gr_fun y) dP) as A'.
  set (nth m2 (@gr_fun y) dP) as B'.
  assert(m1<>m2). { IST. }
  assert(A'<>B'). {
  apply gr_noteq; auto; rewrite <- H ; auto.  }
  assert(CongH A B A' B'). { rewrite <- H10.
  rewrite <- H12. apply H0; auto. }
  pose proof H15 as H15'. 
  apply (CongH_3_exists_Ips A B P) in H15; auto.
  destruct H15 as [P'[?[?[H17 H18']]]]. 
  assert(B'<>P'). { auto. }
  assert(ColH A' B' P') as H7'. { 
  destruct H15 as [?[?[]]]. ColH_P. }
  exists P'. split.
  - split. eapply gr_Cof'; eauto.  
    apply gr_noteq. intros.
    pose proof (@gr_Cof y) as [f].
    exists f. apply H22 in H21,H19,H20.
    repeat split; auto.
    apply (ColH_F A' B'); auto; apply H22; apply nth_In;
    rewrite <- H; auto. apply gr_Cof.
    assert (forall Q', In Q' (@gr_fun y) -> P' <> Q'). {
    intros. intro. subst P'.
    pose proof H19.
    apply In_nth with (d:=dP) in H20 as [m0[]].
    set (nth m0 (@gr_fun x) dP) as Q. 
    assert(Q'<>A'). { destruct H15. tauto. }
    assert(m1<>m0 /\ m2<>m0) as []. 
    { split; IST. }
    pose proof H24 as H24'.
    pose proof H23 as H23'.
    assert(m0<length (@gr_fun x)) as H'.
    { rewrite H; auto. }
    apply H0 in H24, H23; auto.
    assert(A<>Q/\B<>Q) as []. { 
    split; try rewrite<- H10; try rewrite <- H12;
    apply gr_noteq; eauto. }
    assert(Ipsilateral_P B Q A).
    { apply CongH_1_1 in H23,H15'. 
      apply (Cong_Ips B' Q' A'); auto;
      try repeat split; auto;
      apply CongH_symmetry; auto; try tauto;
      rewrite <- H21 ;
      try (rewrite <- H12); try (rewrite <- H10); 
      auto; try tauto. }
    assert(P=Q). { apply (CongH_Ips_P A P Q).
    apply CongH_2 with (E := A')(F:=Q'); auto.
    rewrite <- H21; rewrite <- H10; auto.
    apply Common_Ipsilateral_P with (P:=B);
    apply exc_Ipsilateral_P; auto. }
    assert(P<>Q). { apply H1; 
    apply nth_In; auto. } tauto. }
    split. apply gr_noteq'; auto. apply gr_noteq.
    apply CongH_L_eq; auto. apply gr_noteq.
    set (length (@gr_fun x)) as n.
    intros. set (nth n0 (@gr_fun x) dP) as C. 
    set (nth n0 (@gr_fun y) dP) as C'.
    destruct (classic (ColH A B C)).
    + destruct (classic (n0=m1)). 
      assert(A=C /\ A'=C') as []. { subst n0. 
      split; try rewrite <- H10; auto. }
      rewrite <- H23. rewrite <- H24; auto. 
      destruct (classic (n0=m2)). 
      assert(B=C /\ B'=C') as []. { subst n0. 
      split; try rewrite <- H12; auto. }
      rewrite <- H24. rewrite <- H25; auto.
      apply (CongH_colh A B) with A' B'; auto; try rewrite <- H10;
      try rewrite <- H12; try apply H0;
      try apply gr_noteq; auto;
      try rewrite <- H; auto.
      apply H1. apply nth_In; auto.
    + pose proof H21. apply not_ColH in H21.
      assert(m1<>n0 /\ m2<>n0) as []. { split; IST. }
      apply (CongH_col A B) with A' B'; auto;
      try rewrite <- H10;
      try rewrite <- H12; try apply H0;
      try apply gr_noteq; auto;
      try rewrite <- H; auto. 
      repeat split; apply gr_noteq; try rewrite <- H; auto.
      rewrite H10; rewrite H12.
      destruct H6 as [?[?[]]]. ColH_P.
      assert(P'<>A'). apply H19.
      apply nth_In; auto. rewrite <- H; auto. auto. 
  - intro P0'. intros. 
    destruct H19 as [?[]].
    set (length (@gr_fun x)) as n.
    assert(CongH A P A' P0' /\ CongH B P B' P0') as [].
    { destruct H21 as [?[]].
      assert(P= (nth n ((@gr_fun x)++[P]) dP) /\
      P0'=(nth n ((@gr_fun y)++[P0']) dP)) as [].
      { assert(n - length(@gr_fun x) = 0). lia.
        split; rewrite app_nth2; auto. 
        rewrite H24. auto. rewrite <- H.
        rewrite H24. auto. rewrite <- H. auto. }
      rewrite H24,H25.
      rewrite <- H10. rewrite <- H12. 
      assert((nth m1 (@gr_fun x) dP) = 
      (nth m1 ((@gr_fun x)++[P]) dP) /\ 
      (nth m2 (@gr_fun x) dP) = 
      (nth m2 ((@gr_fun x)++[P]) dP)) as [].
      { split; rewrite app_nth1; auto. }
      assert(A' = (nth m1 ((@gr_fun y)++[P0']) dP) /\ 
      B'= (nth m2 ((@gr_fun y)++[P0']) dP)) as [].
      { split; rewrite app_nth1; auto; rewrite <- H; auto. }
      rewrite H28,H29,H26,H27.
      split; apply H22; try lia;
      rewrite app_length; simpl; lia. }
    apply (only_thPoint A B P A' B'); auto.
    repeat split; auto. destruct H15 as [?[]]; auto.
    assert(P0'<>B'). apply (gr_noteq'_eq (@gr_fun y) P0' H20).
    apply nth_In. rewrite <- H; auto. auto.
    assert(P0'<>A'). apply (gr_noteq'_eq (@gr_fun y) P0' H20).
    apply nth_In. rewrite <- H; auto. auto.
Qed.
 *)


Lemma L1_T28 : forall x y P, CongH_gf x y ->   
  (forall Q, In Q (@gr_fun x) -> P<>Q) -> 
  (exists A B, In A (@gr_fun x) /\ In B (@gr_fun x) 
  /\ A<>B /\ ColH A B P ) -> 
  exists! P', (exists f, forall A', In A' ((@gr_fun y)++[P']) -> Incid_P_F A' f) /\
  (forall n m, n<>m -> n<length ((@gr_fun y)++[P']) -> m < length ((@gr_fun y)++[P'])-> 
  nth n ((@gr_fun y)++[P']) dP <> nth m ((@gr_fun y)++[P']) dP) /\ 
  CongH_L ((@gr_fun x)++[P]) ((@gr_fun y)++[P']).
Proof.
  intros. pose proof H1 as Heq.
  destruct H1 as [A [B[?[?[]]]]].
  assert (P<>A /\ P<>B) as []. { eauto. } 
  pose proof H2 as H2'. pose proof H1 as H1'.
  apply In_nth with (d:=dP) in H1' as [m1[]].
  apply In_nth with (d:=dP) in H2' as [m2[]].
  set (nth m1 (@gr_fun y) dP) as A'.
  set (nth m2 (@gr_fun y) dP) as B'.
  destruct (lem_L1 (@gr_fun x) (@gr_fun y) P) as [P'[]]; 
  try apply gr_noteq; auto.
  exists P'. split. split; auto.
  - pose proof (@gr_Cof y) as [f].
    exists f. intro Q. intros.
    apply in_app_or in H14 as [].
    apply H13. auto.
    simpl in H14. destruct H14.
    subst Q. destruct H as [?[]].
    destruct H11. destruct H16 as [?[]]. 
    apply (ColH_F A' B'); auto; try apply H13; try apply nth_In;
    try rewrite <- H; auto.
    apply gr_noteq; try rewrite <- H; auto. IST.
    apply (Cong_colh A B P); auto.   
    repeat split; auto. 
    rewrite <- H8, <- H10. apply H14; auto. IST.
    rewrite <- H8. apply gr_CongH_eq; auto.
    rewrite <- H10. apply gr_CongH_eq; auto.
    destruct H14. 
  - intros. destruct H13. apply H12; auto.
Qed.


   
(* Lemma L1_T28 : forall x y P, CongH_gf x y ->   
  (forall Q, In Q (@gr_fun x) -> P<>Q) -> 
  (exists A B, In A (@gr_fun x) /\ In B (@gr_fun x) 
  /\ A<>B /\ ColH A B P ) -> 
  exists! P', (exists f, forall A', In A' ((@gr_fun y)++[P']) -> Incid_P_F A' f) /\
  (forall n m, n<>m -> n<length ((@gr_fun y)++[P']) -> m < length ((@gr_fun y)++[P'])-> 
  nth n ((@gr_fun y)++[P']) dP <> nth m ((@gr_fun y)++[P']) dP) /\ 
  CongH_L ((@gr_fun x)++[P]) ((@gr_fun y)++[P']).
Proof.
  intros. destruct H1 as [A [B[?[?[]]]]].
  apply Is_He_P in H4 as []; auto.
  - eapply lem_L1_T28; eauto. exists A,B.
    tauto.
  - apply BetH_Ipsilateral in H4.
    eapply lem_L1_T28; eauto. exists B,A. 
    apply exc_Ipsilateral_P in H4. auto.
  - assert(P<>A). { apply H0; auto. } auto.
Qed.  *)


(* Lemma L4_T28 : forall x y P, CongH_gf x y -> 
  (forall A B C, In A (@gr_fun x) -> In B (@gr_fun x) ->
  In C (@gr_fun x) -> Cof A B C P) ->  
  (forall Q, In Q (@gr_fun x) -> P<>Q) -> 
  (exists A B, In A (@gr_fun x) /\ In B (@gr_fun x) 
  /\ A<>B /\ ColH A B P ) ->
  ~(exists A B C,
  In A (@gr_fun x) /\ In B (@gr_fun x)/\ In C (@gr_fun x) /\
   ~ ColH A B C) ->
  exists P', (exists f, forall A', In A' ((@gr_fun y)++[P']) -> Incid_P_F A' f) /\
  (forall n m, n<>m -> n<length ((@gr_fun y)++[P']) -> m < length ((@gr_fun y)++[P'])-> 
  nth n ((@gr_fun y)++[P']) dP <> nth m ((@gr_fun y)++[P']) dP) /\ 
  CongH_L ((@gr_fun x)++[P]) ((@gr_fun y)++[P']).
Proof.
  intros x y P H H0 H1 H2 Hex.
  destruct H2 as [A [B[?[?[]]]]].
  apply Is_He_P in H5 as []; auto.
  - eapply L1_T28''; eauto. exists A,B.
    tauto.
  - red in H5. apply BetH_Ipsilateral in H5.
    eapply L1_T28''; eauto. exists B,A. 
    apply exc_Ipsilateral_P in H5. auto.
  - assert(P<>A). { apply H1; auto. } auto.
Qed.
 *)


Corollary exists_diff_P : forall A: Point, exists B, A <> B.
Proof.
  intros. pose proof (Incid_3_1 l0).
  destruct H,H,H.
  destruct (classic (A=x)).
  - subst. exists x0; auto.
  - exists x; auto.
Qed. 



Lemma L2_T28 : forall x y P, CongH_gf x y ->  
  (forall Q, In Q (@gr_fun x) -> P<>Q) -> 
  (forall A B C,
  In A (@gr_fun x) -> In B (@gr_fun x) -> In C (@gr_fun x) ->
  ColH A B C) ->
  (forall A B, In A (@gr_fun x) -> In B (@gr_fun x) -> A<>B
   -> ~ ColH A B P ) -> 
  exists P', (exists f, forall A', In A' ((@gr_fun y)++[P']) -> Incid_P_F A' f) /\
  (forall n m, n<>m -> n<length ((@gr_fun y)++[P']) -> m < length ((@gr_fun y)++[P'])-> 
  nth n ((@gr_fun y)++[P']) dP <> nth m ((@gr_fun y)++[P']) dP) /\ 
  CongH_L ((@gr_fun x)++[P]) ((@gr_fun y)++[P']).
Proof.
  intros. destruct H as [H[]].
  set (length (@gr_fun x)) as n.
  destruct (classic (n=0)).
  pose proof (@gr_Cof y) as [f].
  pose proof (Incid_4_2 f) as [P']. 
  exists P'. 
  assert((@gr_fun y) = [] /\ (@gr_fun x) = []) as [].
  { split; apply length_zero_iff_nil; try rewrite <- H; auto. }
  split. exists f. intros. 
  rewrite H8 in H10. destruct H10. subst A'. auto.
  apply in_nil in H10. tauto.
  split; intros. rewrite H8 in H11,H12.
  simpl in H11,H12. assert(m=0/\n0=0) as []. { lia. } 
  destruct H10. rewrite H13. auto.
  split. rewrite H8,H9. auto.
  split; intros; rewrite H9 in H11,H12;
  simpl in H11,H12. assert(m1=0/\m2=0) as []. { lia. } 
  destruct H10. rewrite H14. auto.  
  apply not_ColH in H13 as [].
  assert(m1=0/\m2=0) as []. { lia. } subst m2. subst m1. tauto.
  destruct (classic(n=1)).
  - set(nth 0 (@gr_fun x) dP) as A.
    set(nth 0 (@gr_fun y) dP) as A'.
    pose proof (exists_diff_P A') as [B'].
    assert(P<>A) as H9'. { apply H0.
    apply nth_In. lia. } 
    apply (CongH_1 A P) in H7 as [P'[]]; auto.
    exists P'. (* red in H9. *) split.
    pose proof (Cof_1 A' P') as [f].
    exists f. intros. apply in_app_or in H10 as [].
    apply In_nth with (d:=dP) in H10 as [m[]].
    rewrite <- H in H10.
    assert(m=0). { lia. }
    subst m. rewrite <- H11. tauto. simpl in H10. 
    destruct H10. subst P'. tauto. destruct H10.
    assert (((nth 0 ((@gr_fun y) ++ [P'])) dP) = A' /\ 
    ((nth 0 ((@gr_fun x) ++ [P])) dP) = A) as [].
    { split; rewrite app_nth1; auto; 
      try rewrite <- H; subst n; rewrite H6; auto. }
    assert(((nth 1 ((@gr_fun y) ++ [P']) dP) = P') /\
    ((nth 1 ((@gr_fun x) ++ [P]) dP) = P)) as [].
    { split; rewrite app_nth2; try rewrite <- H; 
      subst n; rewrite H6; auto. } 
    split; intros.  
    rewrite app_length in H14,H15.
    rewrite <- H in H14,H15. simpl in H14,H15.  
    assert((n0=0\/n0=1) /\ (m=0\/m=1)).
    { lia. } 
    assert((n0=0/\m=1) \/ (n0=1/\m=0)).
    { destruct H16,H16,H17; auto; destruct H13;
    rewrite H16; auto. }
    red in H7.
    destruct H17; destruct H17; subst n0; subst m;
    rewrite H9,H11; try tauto. IST.
    split. rewrite app_length,app_length. rewrite <- H. auto.
    split; intros; rewrite app_length in H14,H15;
    simpl in H14,H15.  
    assert((m1=0\/m1=1) /\ (m2=0\/m2=1)).
    { lia. } 
    assert((m1=0/\m2=1) \/ (m1=1/\m2=0)).
    { destruct H16,H16,H17; auto; destruct H13;
    rewrite H17; auto. }
    destruct H17; destruct H17; subst m1; subst m2;
    rewrite H9,H10,H11,H12; auto. 
    apply CongH_1_1; auto. apply not_ColH in H16.
    assert((m1=0\/m1=1) /\ (m2=0\/m2=1) /\ 
    (m0=0\/m0=1)) as [?[]].
    { rewrite app_length in H13. simpl in H13. lia. }
    destruct H17,H18,H19; subst m1; 
    subst m2; subst m0; tauto.
  - assert(n>1). { lia. }
    set(nth 0 (@gr_fun x) dP) as A.
    set(nth 1 (@gr_fun x) dP) as B.
    set(nth 0 (@gr_fun y) dP) as A'.
    set(nth 1 (@gr_fun y) dP) as B'.
    assert(A<>B /\ A'<>B') as []. { 
    split; apply gr_noteq; auto; lia. }
    assert(~ColH A B P). { apply H2; auto;
    apply nth_In; auto. lia. }
    assert(forall m, m<n ->
    ColH A' B' (nth m (@gr_fun y) dP)).
    { intros. destruct (classic(m=0)).
      subst m. pose proof (ColH_tP A' B').
      ColH_P. destruct (classic(m=1)).
      subst m. pose proof (ColH_tP B' A'). 
      ColH_P. set (nth m (@gr_fun x) dP) as Q.
      set (nth m (@gr_fun y) dP) as Q'.
      apply (Cong_colh A B Q); try (apply H3; auto; lia );
      try (repeat split; apply gr_noteq; auto; lia);
      apply H1; apply nth_In; auto. lia. }
    pose proof (exists_unColH A' B' H9) as [Q]. 
    pose proof H12 as H12'.
    apply (CongH_4_exists A B P) in H12 as [Q'[]]; auto.
    assert(B<>P). { apply not_ColH in H10. tauto. }
    assert(B'<>Q'). { apply different_Ipsilateral_S in H12. 
    tauto. } pose proof H15 as H15'.
    apply (CongH_1 B P B' Q') in H15 as [P'[]]; auto.
    assert(~ColH A' B' P') as H11'.
    { apply Ipsilateral_S_notline in H12 as [].
      apply unColH_Ipsilateral_P' with (B:=Q').
      auto. apply exc_Ipsilateral_P; auto. }
    assert(CongaH A B P A' B' P').
    { apply CongH_4_CongaH2 with (C':=Q'); auto.
      apply Ipsilateral_S_notline in H12. tauto. }
    assert(forall m, m<n -> m<>1 -> 
    CongtH B (nth m (@gr_fun x) dP) 
    P B' (nth m (@gr_fun y) dP) P').
    { intros. set(nth m (@gr_fun x) dP) as C.
      set(nth m (@gr_fun y) dP) as C'.
      apply Theorem12; auto.
      apply H2; try apply nth_In; auto.
      apply gr_noteq; auto.
      destruct (classic (m=0)).
      subst m. n_ColH_P.
      apply ColH_n_ColH with (A:=A'); auto.
      apply gr_noteq; auto; lia.
      apply gr_noteq; auto; lia.
      apply H11; auto.
      apply H3; auto.
      assert(ColH B A C). {
      apply H1; apply nth_In; auto. lia. }
      apply Is_He_P in H20 as []; 
      try apply gr_noteq; auto; try lia.
      assert(Ipsilateral_P A' C' B').
      { destruct (classic (m=0)).
        subst m. apply SamePoint_Ipsilateral_P.
        apply gr_noteq; auto; lia.
        apply (Cong_Ips A C B); try (apply H3; lia); auto;
        apply gr_noteq; 
        try rewrite <- H; lia. }
      apply CongH_4_CongaH4 with (A:=A)(A':=A'); auto.
      red in H20. apply CongH_4_exc.
      apply Theorem14 with (A:=A)(A':=A'); auto.
      assert(0<>m). { apply BetH_1_2 in H20. IST. }
      apply (Cong_bet A B C); auto; try (apply H3; lia).
      repeat split; auto; apply gr_noteq; 
      try rewrite <- H; lia. }
    exists P'. split. apply gr_Cof'. apply gr_noteq.
    intros. assert(ColH A0 B0 C). { 
    apply In_nth with (d:=dP) in H19,H20,H21.
    destruct H19,H20,H21,H19,H20,H21.
    rewrite <- H in H19,H20,H21.
    apply H11 in H19,H20,H21. 
    rewrite H22 in H19. rewrite H23 in H20. 
    rewrite H24 in H21.
    apply Incid_1 in H9 as [l[]].
    destruct H19,H20,H21.
    assert(l=x3/\l=x4/\l=x5) as [?[]]. 
    { repeat split; apply H25; tauto. }
    subst l. subst x3. subst x5. exists x4; tauto. }
    destruct H22. pose proof (f_exists x0 P') as [f[]].
    exists f. red in H24. repeat split; auto; apply H24; tauto.
    apply gr_Cof.
    assert(forall Q'0, In Q'0 (@gr_fun y) -> P' <> Q'0) as H22'.
    intros. assert(~ColH A' B' P').
    { apply Ipsilateral_S_notline in H12 as [].
      apply (unColH_Ipsilateral_P' A' B' Q'); auto.
      apply exc_Ipsilateral_P; auto. }
    apply In_nth with (d:=dP) in H19 as [m[]].
    rewrite <- H in H19.
    apply H11 in H19. rewrite H21 in H19. IST.
    split. apply gr_noteq'; auto. apply gr_noteq.
    split. repeat rewrite app_length. auto.
    assert(nth n ((@gr_fun x)++[P]) dP = P /\
    (nth n ((@gr_fun y)++[P']) dP = P')) as [].
    { split; rewrite app_nth2; try rewrite <- H;
      replace (n - length (@gr_fun x)) with 0; auto; lia. }
    assert (forall m1 m2, m1 <> m2 ->
    m1 < length ((@gr_fun x) ++ [P]) ->
    m2 < length ((@gr_fun x) ++ [P]) ->
    CongH (nth m1 ((@gr_fun x) ++ [P]) dP) (nth m2 ((@gr_fun x) ++ [P]) dP)
    (nth m1 ((@gr_fun y) ++ [P']) dP) (nth m2 ((@gr_fun y) ++ [P']) dP)).
    intros. 
    assert(m1=n\/m1<n).
    { rewrite app_length in H22. simpl in H22. lia. }
    assert(m2=n\/m2<n). {     
    rewrite app_length in H23. simpl in H23. lia. }
    destruct H24,H25.
    rewrite <- H25 in H24. tauto.
    subst m1. rewrite H19,H20.
    rewrite app_nth1,app_nth1; try rewrite <- H; auto.
    apply CongH_1_1.
    destruct (classic (m2=1)). subst m2; auto.
    apply H18 in H24; auto. apply H24.
    subst m2. rewrite H19,H20.
    rewrite app_nth1,app_nth1; try rewrite <- H; auto.
    destruct (classic (m1=1)). subst m1; auto.
    apply H18 in H25; auto. apply H25.
    repeat rewrite app_nth1; auto; lia.
    split; auto. intros. 
    assert((m0=n\/m0<n) /\ (m1=n\/m1<n) /\ 
    (m2=n\/m2<n)) as [?[]].
    { rewrite app_length in H22,H23,H24. 
      simpl in H24,H23,H22. lia. }
    pose proof H25 as H29'. apply not_ColH in H25.
    assert(m1<>m2 /\ m0<>m1 /\ m0<>m2) as [?[]]. 
    { repeat split; IST. }
    destruct H26,H27,H28. 
    subst m0. subst m1. tauto.
    subst m0. subst m1. tauto.
    subst m0. subst m2. tauto.
    subst m0. 
    apply Theorem18; eauto.
    n_ColH_P. eapply Cong_uncolh; eauto; try n_ColH_P.
    rewrite H20.
    rewrite app_nth1,app_nth1; try rewrite <- H; auto.
    repeat split; auto; try (apply H22'; 
    apply nth_In; rewrite <- H; auto).
    apply gr_noteq; auto; rewrite <- H; auto.
    subst m1. subst m2. tauto.
    subst m1. 
    apply Theorem18; eauto.
    n_ColH_P. eapply Cong_uncolh; eauto; try n_ColH_P.
    rewrite H20.
    rewrite app_nth1,app_nth1; try rewrite <- H; auto.
    repeat split; auto;
    try (apply gr_noteq; auto; rewrite <- H; auto).
    assert(P'<>nth m0 (@gr_fun y) dP). 
    { apply H22'. apply nth_In; auto. rewrite <- H. auto. }
    auto. assert(P'<>nth m2 (@gr_fun y) dP). 
    { apply H22'. apply nth_In; auto. rewrite <- H. auto. }
    auto. subst m2. 
    apply Theorem18; eauto.
    n_ColH_P. eapply Cong_uncolh; eauto; try n_ColH_P.
    rewrite H20.
    rewrite app_nth1,app_nth1; try rewrite <- H; auto.
    repeat split; auto;
    try (apply gr_noteq; auto; rewrite <- H; auto).
    assert(P'<>nth m0 (@gr_fun y) dP). 
    { apply H22'. apply nth_In; auto. rewrite <- H. auto. }
    auto. 
    apply H22'. apply nth_In; auto. rewrite <- H. auto. 
    repeat rewrite app_nth1; auto; try rewrite <- H; auto.
    apply H4; auto. 
    rewrite app_nth1,app_nth1,app_nth1 in H29'; auto.
Qed.
 
Lemma exists_He : forall A B C P , Cof A B C P -> ~ ColH A B C -> ~ ColH A B P
  -> exists P', ColH A C P' /\ Heteromeral_S A B P P'.
Proof.
  intros. pose proof H0 as H0'. 
  apply Is_or_He with (D:=P) in H0 as []; auto.
  - assert(C<>A). { apply not_ColH in H0'. IST. }
    apply BetH_2 in H2 as [P1].
    apply BetH_Heteromeral_S with (D:=P1) in H0'; auto.
    exists P1. split. apply BetH_1_1 in H2. ColH_P.
    apply Ipsilateral_Heteromeral_S with (C:=C).
    apply exc_Ipsilateral_S; auto.
    apply exc_Heteromeral_S; auto.
  - exists C. split. pose proof ( ColH_tP C A). ColH_P.
    apply exc_Heteromeral_S; auto.
Qed.

(* Lemma exists_He : forall A B C P , Cof A B C P -> ~ ColH A B C -> ~ ColH A B P
  -> exists P', ColH A C P' /\ Heteromeral_S A B P P'.
Proof.
  intros. pose proof H0 as H0'. 
  apply Is_or_He with (D:=P) in H0 as []; auto.
  - assert(C<>A). { apply not_ColH in H0'. IST. }
    apply BetH_2 in H2 as [P1].
    apply BetH_Heteromeral_S with (D:=P1) in H0'; auto.
    exists P1. split. apply BetH_1_1 in H2. ColH_P.
    apply Ipsilateral_Heteromeral_S with (C:=C).
    apply exc_Ipsilateral_S; auto.
    apply exc_Heteromeral_S; auto.
  - exists C. split. pose proof ( ColH_tP C A). ColH_P.
    apply exc_Heteromeral_S; auto.
Qed.
 *)



Lemma in_app_or' : forall L (A B : Point), In A (L++[B]) -> In A L \/ A = B.
Proof.
  intros. apply in_app_or in H. destruct H. auto.
  simpl in H. destruct H. auto. destruct H.
Qed. 
   

Lemma in_eq' : forall (A:Point) l, In A (l++[A]).
Proof.
  intros. rewrite in_rev, rev_unit. apply in_eq.
Qed.

Lemma in_cons' : forall (A B : Point) l, In B l -> In B ( l++[A]).
Proof.
  intros. rewrite in_rev,rev_unit. 
  apply in_cons. rewrite <- in_rev; auto.
Qed.

Lemma remove_inc : forall (L: list Point) P P', incl (L++[P]) ((L++[P'])++[P]).
Proof.
  intros. apply incl_app_app; 
  try apply incl_appl; apply incl_refl.
Qed. 

Lemma app_eq : forall m L P1 P, m<length L ->
      nth m ((L++[P1])++[P]) dP = nth m (L++[P]) dP. 
Proof.
  intros. repeat rewrite app_nth1; auto.
  rewrite last_length. auto. 
Qed. 
     
      
Lemma length_eq : forall L P1 P, (nth (length (L++[P1])) ((L++[P1])++[P]) dP) = 
      (nth (length L) (L++[P]) dP) .
Proof. 
  intros. rewrite nth_middle,nth_middle. auto.
Qed. 


Lemma noteq_remove : forall L P P1 n m,
  (forall n m, n<>m -> n < (length ((L++[P1])++[P])) -> 
  m < (length ((L++[P1])++[P])) ->
  nth n ((L++[P1])++[P]) dP <> nth m ((L++[P1])++[P]) dP) -> 
  n<>m -> n < length (L++[P]) -> m < length (L++[P]) -> 
  nth n (L++[P]) dP <> nth m (L++[P]) dP.
Proof.
  intros. rewrite last_length in H1,H2.
  apply lt_or in H1,H2. destruct H1,H2;
  pose proof H1; pose proof H2.
  apply app_eq with (P1:=P1) (P:=P) in H1,H2.
  rewrite <- H1, <- H2. apply H; auto; 
  rewrite last_length,last_length; auto.
  apply app_eq with (P1:=P1) (P:=P) in H1.
  rewrite H4. rewrite <- length_eq with (P1:=P1).
  rewrite <- H1. apply H; auto;
  rewrite last_length. lia. rewrite last_length; auto.
  rewrite last_length,last_length; auto.
  apply app_eq with (P1:=P1) (P:=P) in H2.
  rewrite H1. rewrite <- length_eq with (P1:=P1).
  rewrite <- H2. apply H; auto;
  rewrite last_length. lia. 
  rewrite last_length,last_length; auto.
  rewrite last_length; auto. destruct H0. rewrite H4. auto.
Qed.

Lemma remove_Cong : forall L1 L2 P P1 P' P1',
   CongH_L ((L1++[P1])++[P]) ((L2++[P1'])++[P']) -> 
   CongH_L (L1++[P])(L2++[P']).
Proof.
  intros. destruct H as [?[]]. 
  assert(length (L1 ++ [P]) = length (L2 ++ [P'])).
  { repeat rewrite last_length in *. auto. }
  split; auto. 
  assert(length L1 = length L2). 
  { rewrite last_length,last_length in H2. auto. }
  assert((nth (length L1) (L1 ++ [P]) dP) = 
  (nth (length (L1++[P1])) ((L1 ++ [P1])++[P]) dP)).
  { rewrite <- length_eq with (P1:=P1). auto. }
  assert((length (L1 ++ [P1]))= (length (L2 ++ [P1']))).
  { rewrite last_length,last_length. auto. }
  assert((nth (length L2) (L2 ++ [P']) dP) = 
  (nth (length (L1++[P1])) ((L2 ++ [P1'])++[P']) dP)).
  { rewrite H5. rewrite <- length_eq with (P1:=P1'). auto. }
  split; intros.
  - assert(m1<(length ((L1 ++ [P1]) ++ [P])) /\
    m2<(length ((L1 ++ [P1]) ++ [P]))) as [].
    { rewrite last_length in *. rewrite last_length. lia. }
    rewrite last_length in H8,H9.
    apply lt_or in H8,H9. destruct H8,H9;
    pose proof H8; pose proof H9;
    pose proof H8 as H8'; pose proof H9 as H9'. 
    rewrite H3 in H12,H13.
    apply app_eq with (P1:=P1) (P:=P) in  H8,H9.
    apply app_eq with (P1:=P1') (P:=P') in H12,H13.
    rewrite <- H8, <- H9, <- H12, <- H13. apply H0; auto.
    apply app_eq with (P1:=P1) (P:=P) in H8. rewrite H3 in H12.
    apply app_eq with (P1:=P1') (P:=P') in H12.
    rewrite H9,H4,<-H8,<- H12. rewrite H3, H6,H5.
    apply H0; auto; rewrite last_length. rewrite <- H3. lia.
    rewrite last_length,last_length,H3. auto.
    apply app_eq with (P1:=P1) (P:=P) in H9. rewrite H3 in H13.
    apply app_eq with (P1:=P1') (P:=P') in H13.
    rewrite H8,H4,<-H9,<- H13. rewrite H3,H6,H5.
    apply H0; auto; rewrite last_length. rewrite <- H3. lia.
    rewrite last_length,last_length,H3. auto.
    destruct H7. rewrite H9. auto.
  - pose proof H10. apply not_ColH in H10.
    assert((m0<(length L1)/\ m1<(length L1) /\ m2<(length L1)) \/
    (m0=(length L1)/\ m1<(length L1) /\ m2<(length L1)) \/ 
    (m0<(length L1)/\ m1=(length L1) /\ m2<(length L1)) \/
    (m0<(length L1)/\ m1<(length L1) /\ m2=(length L1))).
    { rewrite last_length in H7,H8,H9. apply lt_or in H7,H8,H9.
      destruct H7,H8,H9; try tauto; try subst m1; 
      try subst m2; try subst m0; tauto. }
    assert(forall m, m<length L1 -> 
    nth m (L1 ++ [P]) dP = (nth m ((L1 ++ [P1]) ++ [P]) dP) /\
    nth m (L2 ++ [P']) dP = (nth m ((L2 ++ [P1']) ++ [P']) dP)) as Hm.
    { intros. split; rewrite app_eq; auto. rewrite <- H3; auto. } 
    assert(forall m0 m1 m2, m0 < length L1 ->
     m1 < length L1 -> m2 = length L1 -> 
     ~ ColH (nth m0 (L1 ++ [P]) dP) (nth m1 (L1 ++ [P]) dP)
        (nth m2 (L1 ++ [P]) dP) ->
     CongaH (nth m0 (L1 ++ [P]) dP) (nth m1 (L1 ++ [P]) dP) 
    (nth m2 (L1 ++ [P]) dP) (nth m0 (L2 ++ [P']) dP) 
    (nth m1 (L2 ++ [P']) dP) (nth m2 (L2 ++ [P']) dP) /\
     CongaH (nth m1 (L1 ++ [P]) dP) (nth m2 (L1 ++ [P]) dP) 
    (nth m0 (L1 ++ [P]) dP) (nth m1 (L2 ++ [P']) dP) 
    (nth m2 (L2 ++ [P']) dP) (nth m0 (L2 ++ [P']) dP) /\
     CongaH (nth m1 (L1 ++ [P]) dP) (nth m0 (L1 ++ [P]) dP) 
    (nth m2 (L1 ++ [P]) dP) (nth m1 (L2 ++ [P']) dP) 
    (nth m0 (L2 ++ [P']) dP) (nth m2 (L2 ++ [P']) dP)) as Ha.
    { intros. assert(forall m, m<=length L1 -> m<length (L2++[P])) as He.  
      { intros. rewrite last_length, <- H3. lia. } 
      rewrite <- app_eq with (P1:=P1); auto.
      rewrite <- app_eq with (m:=m4)(P1:=P1); auto.
      rewrite <- app_eq with (m:=m3)(L:=L2)(P1:=P1'); try rewrite <- H3; auto.
      rewrite <- app_eq with (m:=m4)(L:=L2)(P1:=P1'); try rewrite <- H3; auto.
      rewrite H15. rewrite <- length_eq with (P1:=P1).
      rewrite H3. rewrite <- length_eq with (L:=L2)(P1:=P1').
      rewrite <- H5. rewrite <- app_eq with (P1:=P1) in H16; auto.
      rewrite <- app_eq with (m:=m4)(P1:=P1) in H16; auto.
       rewrite H15, <- length_eq with (P1:=P1) in H16.
      repeat split; apply H1; auto; try n_ColH_P; 
      try rewrite last_length, last_length; try lia;
      rewrite last_length; auto. }
    destruct H12 as [?|[?|[|]]]; destruct H12,H13.
    pose proof H12 as H12'.
    pose proof H13 as H13'. pose proof H14 as H14'.
    apply Hm in H12,H13,H14. destruct H12,H13,H14.
    rewrite H12, H13, H14, H15, H16, H17.
    apply H1; auto; try rewrite last_length, last_length; auto.
    rewrite <- H12, <- H13, <- H14. auto.
    apply (Ha m1 m2) in H12; auto. apply CongH_4_exc. tauto. n_ColH_P.
    apply (Ha m0 m2) in H13; auto. apply CongH_4_exc. tauto. n_ColH_P.
    apply Ha; auto. n_ColH_P.
Qed.


Lemma noteq_exc : forall L P P1 n m,
  (forall n m, n<>m -> n < (length ((L++[P1])++[P])) -> m < (length ((L++[P1])++[P])) ->
   nth n ((L++[P1])++[P]) dP <> nth m ((L++[P1])++[P]) dP) -> 
  n<>m -> n < length ((L++[P])++[P1]) -> m < length ((L++[P])++[P1]) -> 
  nth n ((L++[P])++[P1]) dP <> nth m ((L++[P])++[P1]) dP.
Proof.
  intros. assert(forall n m, n<>m -> n < S (length L) ->
   m < (S (length L)) -> nth n (L ++ [P]) dP <> nth m (L ++ [P]) dP).
  { intros. apply noteq_remove with (P1:=P1); auto; rewrite last_length; auto. }
  assert(forall n m, n<>m -> n < (length L) ->
  m < (length L) -> nth n L dP <> nth m L dP).
  { intros. apply H3 in H4; try rewrite last_length; auto.
    rewrite app_nth1 in H4; auto. 
    rewrite app_nth1 with (l':=[P]) in H4; auto. }
  assert(forall m, m< length L -> nth m L dP <> P1).
  { intros. assert(m0 <> (length L)). { lia. } 
    apply H in H6; try rewrite last_length,last_length; auto. 
    rewrite app_nth1,app_nth1 in H6; try rewrite last_length; auto.
    rewrite app_nth1 with (l:=(L++[P1])) in H6.
    rewrite nth_middle in H6; auto. rewrite last_length; auto. }  
  assert(P<>P1) as H'. { rewrite <- (nth_middle L nil P1 dP).
  rewrite <- (nth_middle (L++[P1]) nil P dP).
  replace (nth (length L) (L ++ [P1]) dP) with (nth (length L) ((L ++ [P1])++[P]) dP).
  apply H; try rewrite last_length,last_length; auto.
  rewrite last_length. lia. rewrite last_length. lia. rewrite app_nth1; auto.
  rewrite last_length; auto. }
  assert(nth (length L) ((L ++ [P]) ++ [P1]) dP = P) as HP.
  { rewrite app_nth1,nth_middle. auto. rewrite last_length; auto. }
  assert(nth (S (length L)) ((L ++ [P]) ++ [P1]) dP = P1) as HP'.
  { replace (S (length L)) with (length (L++[P])).
    rewrite nth_middle. auto. rewrite last_length; auto. }
  assert((n<length L \/ n=length L \/ n=(S (length L))) /\
  (m<length L \/ m=length L \/ m=(S (length L)))).
  { rewrite last_length,last_length in H1,H2. lia. }
  destruct H6.
  destruct H6 as [?|[|]]; destruct H7 as [?|[|]].
  - rewrite app_nth1,app_nth1,app_nth1,app_nth1; try rewrite last_length; auto.
  - rewrite app_nth1; try rewrite last_length; auto. 
    rewrite app_nth1 with (l':=[P1]); auto; try rewrite last_length; try lia.
    apply H3; auto. lia.
  - rewrite H7. rewrite <- last_length with (a:=P).
    rewrite nth_middle with (l:=(L ++ [P])).
    rewrite app_eq,app_nth1; auto.
  - rewrite app_nth1. rewrite app_nth1 with (l:=(L++[P])).
    apply H3; auto. lia. rewrite last_length; auto.
    rewrite last_length; lia.
  - destruct H0. rewrite H7; tauto.
  - rewrite H6,H7,HP,HP'; auto. 
  - rewrite H6. rewrite <- last_length with (a:=P).
    rewrite nth_middle with (l:=(L ++ [P])).
    rewrite app_eq,app_nth1; auto. apply H5 in H7. auto.
  - rewrite H6,H7,HP,HP'; auto. 
  - destruct H0. rewrite H7; tauto.
Qed.

Lemma exc_Cong : forall L1 L2 P P1 P' P1',
   CongH_L ((L1++[P1])++[P]) ((L2++[P1'])++[P']) -> 
   CongH_L ((L1++[P])++[P1])((L2++[P'])++[P1']).
Proof.
  intros. destruct H as [?[]]. 
  assert(length L1 = length L2).
  { repeat rewrite last_length in H. lia. }
  assert (length (L1++[P1]) = (length (L2++[P1'])) /\
  length (L1++[P]) = (length (L2++[P']))) as [H2' H2''].
  { split; rewrite last_length,last_length; auto. }
  split. repeat rewrite last_length in *. auto.
  assert(forall m, m<length L1 -> (nth m ((L1 ++ [P1]) ++ [P]) dP) = 
  (nth m ((L1 ++ [P]) ++ [P1]) dP) /\ (nth m ((L2 ++ [P1']) ++ [P']) dP) = 
  (nth m ((L2 ++ [P']) ++ [P1']) dP)).
  { intros. split; rewrite app_eq,app_eq,app_nth1,app_nth1; 
    try rewrite <- H2; auto. }
  assert((nth (length (L1++[P1])) ((L1 ++ [P1]) ++ [P]) dP) = 
  (nth (length L1) ((L1 ++ [P]) ++ [P1]) dP) /\ 
  (nth (length L1) ((L1 ++ [P1]) ++ [P]) dP) = 
  (nth (length (L1++[P])) ((L1 ++ [P]) ++ [P1]) dP)) as [].
  { split; rewrite nth_middle; rewrite app_nth1,nth_middle; 
    auto; rewrite last_length; auto. }
  assert((nth (length (L1++[P1])) ((L2 ++ [P1']) ++ [P']) dP) = 
  (nth (length L1) ((L2 ++ [P']) ++ [P1']) dP) /\ 
  (nth (length L1) ((L2 ++ [P1']) ++ [P']) dP) = 
  (nth (length (L1++[P])) ((L2 ++ [P']) ++ [P1']) dP)) as [].
  { split; rewrite H2; try rewrite H2'; try rewrite H2'';
    rewrite nth_middle; rewrite app_nth1,nth_middle; 
    auto; rewrite last_length; auto. }
  assert(forall m, m < length ((L1 ++ [P]) ++ [P1]) -> m < length L1
  \/ m =(length (L1++[P])) \/ m=length L1).
  { intros. rewrite last_length,last_length in *. lia. }
  split; intros.
  - assert (forall m1 m2, m1<>m2 -> m1 < length L1 -> 
    m2 = length (L1 ++ [P]) ->
    CongH (nth m1 ((L1 ++ [P]) ++ [P1]) dP) (nth m2 ((L1 ++ [P]) ++ [P1]) dP)
    (nth m1 ((L2 ++ [P']) ++ [P1']) dP) (nth m2 ((L2 ++ [P']) ++ [P1']) dP)) as Ha.
    { intros. pose proof H13 as H13'. pose proof H14 as H14'.
      apply H3 in H13 as []. rewrite <- H13, <- H15, H14, <- H5, <- H7.
      apply H0; try rewrite last_length,last_length; try lia. }
    assert (forall m1 m2, m1<>m2 -> m1 < length L1 -> 
    m2 = (length L1) ->
    CongH (nth m1 ((L1 ++ [P]) ++ [P1]) dP) (nth m2 ((L1 ++ [P]) ++ [P1]) dP)
    (nth m1 ((L2 ++ [P']) ++ [P1']) dP) (nth m2 ((L2 ++ [P']) ++ [P1']) dP)) as Hb.
   { intros. pose proof H13 as H13'. pose proof H14 as H14'.
     apply H3 in H13 as []. rewrite <- H13, <- H15, H14, <- H4, <- H6.
     apply H0; try rewrite last_length; 
     try rewrite last_length; try rewrite last_length; try lia. }
     assert (forall m1 m2, m1<>m2 -> m1 = length L1 -> 
    m2 = (length (L1++[P])) ->
    CongH (nth m1 ((L1 ++ [P]) ++ [P1]) dP) (nth m2 ((L1 ++ [P]) ++ [P1]) dP)
    (nth m1 ((L2 ++ [P']) ++ [P1']) dP) (nth m2 ((L2 ++ [P']) ++ [P1']) dP)) as Hc.
   { intros. rewrite H13, H14, <- H4, <- H5, <- H6, <- H7.
     apply H0; try rewrite last_length;
     try rewrite last_length; try rewrite last_length; try lia. }
    apply H8 in H10,H11. destruct H10 as [?|[|]]; destruct H11 as [?|[|]];
    try (destruct H9; rewrite H11; tauto).
    + pose proof H10 as H10'. pose proof H11 as H11'.
      apply H3 in H10,H11 as []. destruct H10.
      rewrite <- H10, <- H11, <- H12, <- H13. apply H0; 
      try rewrite last_length,last_length; auto.
    + apply Ha; auto.
    + apply Hb; auto.
    + apply CongH_1_1. apply Ha; auto.
    + apply CongH_1_1. apply Hc; auto.
    + apply CongH_1_1. apply Hb; auto.
    + apply Hc; auto.
  - assert (forall m0 m1 m2, m0<length L1 -> m1<length L1 -> m2=length L1 -> 
    ~ ColH (nth m0 ((L1 ++ [P]) ++ [P1]) dP) (nth m1 ((L1 ++ [P]) ++ [P1]) dP)
      (nth m2 ((L1 ++ [P]) ++ [P1]) dP) ->
     CongaH (nth m0 ((L1 ++ [P]) ++ [P1]) dP) (nth m1 ((L1 ++ [P]) ++ [P1]) dP)
    (nth m2 ((L1 ++ [P]) ++ [P1]) dP) (nth m0 ((L2 ++ [P']) ++ [P1']) dP)
    (nth m1 ((L2 ++ [P']) ++ [P1']) dP) (nth m2 ((L2 ++ [P']) ++ [P1']) dP) /\
    CongaH (nth m1 ((L1 ++ [P]) ++ [P1]) dP) (nth m0 ((L1 ++ [P]) ++ [P1]) dP)
    (nth m2 ((L1 ++ [P]) ++ [P1]) dP) (nth m1 ((L2 ++ [P']) ++ [P1']) dP)
    (nth m0 ((L2 ++ [P']) ++ [P1']) dP) (nth m2 ((L2 ++ [P']) ++ [P1']) dP) /\
    CongaH (nth m0 ((L1 ++ [P]) ++ [P1]) dP) (nth m2 ((L1 ++ [P]) ++ [P1]) dP)
    (nth m1 ((L1 ++ [P]) ++ [P1]) dP) (nth m0 ((L2 ++ [P']) ++ [P1']) dP)
    (nth m2 ((L2 ++ [P']) ++ [P1']) dP) (nth m1 ((L2 ++ [P']) ++ [P1']) dP)) as Ha.
   { intros. pose proof H13 as H13'. pose proof H14 as H14'.
     apply H3 in H13,H14 as []. destruct H13. 
     rewrite <- H13, <- H14, <- H17, <- H18, H15, <- H4, <- H6.
     repeat split; apply H1; auto; try rewrite H13, H14, H4,<-H15; auto; try n_ColH_P;
     try repeat rewrite last_length; try lia. } 
    assert (forall m0 m1 m2, m0<length L1 -> m1<length L1 -> m2=(length (L1 ++ [P])) -> 
    ~ ColH (nth m0 ((L1 ++ [P]) ++ [P1]) dP) (nth m1 ((L1 ++ [P]) ++ [P1]) dP)
      (nth m2 ((L1 ++ [P]) ++ [P1]) dP) ->
    CongaH (nth m0 ((L1 ++ [P]) ++ [P1]) dP) (nth m1 ((L1 ++ [P]) ++ [P1]) dP)
    (nth m2 ((L1 ++ [P]) ++ [P1]) dP) (nth m0 ((L2 ++ [P']) ++ [P1']) dP)
    (nth m1 ((L2 ++ [P']) ++ [P1']) dP) (nth m2 ((L2 ++ [P']) ++ [P1']) dP) /\
    CongaH (nth m1 ((L1 ++ [P]) ++ [P1]) dP) (nth m0 ((L1 ++ [P]) ++ [P1]) dP)
    (nth m2 ((L1 ++ [P]) ++ [P1]) dP) (nth m1 ((L2 ++ [P']) ++ [P1']) dP)
    (nth m0 ((L2 ++ [P']) ++ [P1']) dP) (nth m2 ((L2 ++ [P']) ++ [P1']) dP) /\
    CongaH (nth m0 ((L1 ++ [P]) ++ [P1]) dP) (nth m2 ((L1 ++ [P]) ++ [P1]) dP)
    (nth m1 ((L1 ++ [P]) ++ [P1]) dP) (nth m0 ((L2 ++ [P']) ++ [P1']) dP)
    (nth m2 ((L2 ++ [P']) ++ [P1']) dP) (nth m1 ((L2 ++ [P']) ++ [P1']) dP)) as Hb.
    { intros. pose proof H13 as H13'. pose proof H14 as H14'.
     apply H3 in H13,H14 as []. destruct H13. 
     rewrite <- H13, <- H14, <- H17, <- H18, H15, <- H5, <- H7.
     repeat split; apply H1; auto; try rewrite H13, H14, H5,<-H15; auto; try n_ColH_P;
     try repeat rewrite last_length; try lia. } 
    assert (forall m0 m1 m2, m0<length L1 -> m1 = length L1 -> m2= (length (L1 ++ [P])) -> 
    ~ ColH (nth m0 ((L1 ++ [P]) ++ [P1]) dP) (nth m1 ((L1 ++ [P]) ++ [P1]) dP)
      (nth m2 ((L1 ++ [P]) ++ [P1]) dP) ->
     CongaH (nth m0 ((L1 ++ [P]) ++ [P1]) dP) (nth m1 ((L1 ++ [P]) ++ [P1]) dP)
    (nth m2 ((L1 ++ [P]) ++ [P1]) dP) (nth m0 ((L2 ++ [P']) ++ [P1']) dP)
    (nth m1 ((L2 ++ [P']) ++ [P1']) dP) (nth m2 ((L2 ++ [P']) ++ [P1']) dP) /\
    CongaH (nth m1 ((L1 ++ [P]) ++ [P1]) dP) (nth m0 ((L1 ++ [P]) ++ [P1]) dP)
    (nth m2 ((L1 ++ [P]) ++ [P1]) dP) (nth m1 ((L2 ++ [P']) ++ [P1']) dP)
    (nth m0 ((L2 ++ [P']) ++ [P1']) dP) (nth m2 ((L2 ++ [P']) ++ [P1']) dP) /\
    CongaH (nth m0 ((L1 ++ [P]) ++ [P1]) dP) (nth m2 ((L1 ++ [P]) ++ [P1]) dP)
    (nth m1 ((L1 ++ [P]) ++ [P1]) dP) (nth m0 ((L2 ++ [P']) ++ [P1']) dP)
    (nth m2 ((L2 ++ [P']) ++ [P1']) dP) (nth m1 ((L2 ++ [P']) ++ [P1']) dP)) as Hc.
   { intros. pose proof H13 as H13'. apply H3 in H13 as [].
     rewrite <- H13, <- H17, H14, H15, <- H4, <- H5, <- H6, <- H7.
     repeat split; apply H1; auto; try rewrite H13, H4, H5, <- H14, <-H15; auto; try n_ColH_P;
     try repeat rewrite last_length; try lia. }
    pose proof H12 as H12'. apply not_ColH in H12.
    apply H8 in H9,H10,H11. 
    destruct H9 as [?|[|]]; destruct H10 as [?|[|]]; destruct H11 as [?|[|]];
    try (subst m0; subst m1; tauto); try (subst m0; subst m2; tauto);
    try (subst m1; subst m2; tauto).
    + pose proof H9 as H9'.
      pose proof H10 as H10'. pose proof H11 as H11'.
      apply H3 in H9,H10,H11 as []. destruct H9,H10.
      rewrite <- H9,<- H10, <- H11, <- H13, <- H14, <- H15. apply H1; auto;
      try rewrite H9, H10, H11; auto;
      try rewrite last_length,last_length; auto.
    + apply (Hb m0 m1 m2); auto.
    + apply (Ha m0 m1 m2); auto.
    + (* apply CongH_4_exc. *) 
      apply (Hb m0 m2) in H10; auto. 
      tauto. n_ColH_P.
    + apply (Hc m0 m2) in H10; auto. tauto.
      n_ColH_P.
    + apply (Ha m0 m2) in H10; auto. tauto.
      n_ColH_P.
    + apply (Hc m0 m1); auto.
    + apply (Hb m1 m2) in H9; auto. 
      apply CongH_4_exc. tauto. n_ColH_P.
    + apply (Hc m1 m2) in H9; auto. 
      apply CongH_4_exc. tauto. n_ColH_P.
    + apply (Hc m2 m1) in H9; auto. 
      apply CongH_4_exc. tauto. n_ColH_P. 
    + apply (Ha m1 m2) in H9; auto. 
      apply CongH_4_exc. tauto. n_ColH_P.
    + apply (Hc m1 m0) in H11; auto. 
      tauto. n_ColH_P.
    + apply (Hc m2 m0) in H10; auto. 
      apply CongH_4_exc. tauto. n_ColH_P.
Qed.

Lemma Cof_in : forall L P f, Incid_P_F P f -> (forall A, In A L -> Incid_P_F A f)
  -> (forall A, In A (L++[P]) -> Incid_P_F A f).
Proof.
  intros. apply in_app_or' in H1 as []; auto.
  subst A. auto.
Qed.

Lemma noteq_in : forall L (P Q : Point), Q <> P -> (forall A, In A L -> Q<>A)
  -> (forall A, In A (L++[P]) -> Q<>A).
Proof.
  intros. apply in_app_or' in H1 as []; auto.
  subst A. auto.
Qed.

Lemma exc_in : forall L P P1 (A : Point), (In A ((L++[P])++[P1])) -> (In A ((L++[P1])++[P])).
Proof.
  intros. apply in_app_or' in H as [].
  apply in_app_or' in H as [].
  apply in_cons',in_cons'. auto.
  subst A. apply in_eq'. subst A. apply in_cons',in_eq'.
Qed.

Lemma L3_T28': forall x y P P1 P2 A B C, CongH_gf x y -> 
  (forall A B C, In A (@gr_fun x) -> In B (@gr_fun x) ->
  In C (@gr_fun x) -> Cof A B C P) -> 
  (forall Q, In Q (@gr_fun x) -> P<>Q) -> 
  In A (@gr_fun x) -> In B (@gr_fun x) -> In C (@gr_fun x) ->
  ~ ColH A B C -> In P1 (@gr_fun x) -> ColH A B P2 -> ColH P P1 P2
  -> (forall Q, In Q (@gr_fun x) -> P2<>Q) ->
  (forall A B, In A (@gr_fun x) -> In B (@gr_fun x) -> A<>B
   -> ~ ColH A B P ) ->
  exists! P' , (exists f, forall A', In A' ((@gr_fun y)++[P']) -> Incid_P_F A' f) /\
  (forall n m, n<>m -> n<length ((@gr_fun y)++[P']) -> m < length ((@gr_fun y)++[P'])-> 
  nth n ((@gr_fun y)++[P']) dP <> nth m ((@gr_fun y)++[P']) dP) /\ 
  CongH_L ((@gr_fun x)++[P]) ((@gr_fun y)++[P']).
Proof.
  intros. 
  assert(Cof A B C P). { apply H0; auto. }
  assert(A<>B). { apply not_ColH in H5. tauto. }
  assert(~ColH A B P). { apply H10; auto. }
  pose proof (@gr_Cof x) as [f].
  pose proof H5 as H5'.
  apply Incid_4_1 in H5 as [f1[]].
  assert(f1=f). { apply H15. auto. }
  subst f1. assert(Incid_P_F P2 f). {
  apply (ColH_F A B); auto. }
  assert(Incid_P_F P1 f). { apply H14. auto. }
  assert(P1<>P2) as Hneq. { apply H9 in H6; auto. }
  assert(Incid_P_F P f). {
  apply (ColH_F P1 P2); auto. ColH_P. } 
  assert(forall A B C, In A (@gr_fun x) -> In B (@gr_fun x) ->
  In C (@gr_fun x) -> Cof A B C P2).
  { intros. exists f. repeat split; auto. }
  assert(exists A B, In A (@gr_fun x) /\
    In B (@gr_fun x) /\ A <> B /\ ColH A B P2).
  { exists A,B. auto. }
  assert(exists A B C, In A (@gr_fun x) /\ In B (@gr_fun x) /\
  In C (@gr_fun x) /\ ~ ColH A B C).
  { exists A,B,C. auto. }
  destruct (L1_T28 x y P2) as [P2'[]]; auto.
  destruct H22 as [?[]].
  set (add_graph x P2 H19 H9) as x'.
  set (Build_graph_f ((@gr_fun y)++[P2']) H22 H24) as y'.
  assert(CongH_gf x' y'). { red. auto. }
  assert(forall Q, In Q (@gr_fun x') -> P <> Q).
  { intros. apply in_app_or' in H27 as [].
    apply H1; auto. subst Q. IST. }
  assert(forall A B C, In A (@gr_fun x') -> In B (@gr_fun x') ->
  In C (@gr_fun x') -> Cof A B C P).
  { intros. exists f. apply in_app_or' in H28,H29,H30.
    destruct H28,H29,H30; try subst A0; try subst B0; try subst C0; 
    repeat split; auto. }
  assert(exists A B, In A (@gr_fun x') /\ In B (@gr_fun x') /\ 
  A <> B /\ ColH A B P).
  { exists P1,P2. repeat split; auto.
    apply in_cons'; auto. apply in_eq'. ColH_P. }
  assert(exists A B C, In A (@gr_fun x') /\ In B (@gr_fun x') /\
    In C (@gr_fun x') /\ ~ ColH A B C).
  { exists A,B,C. repeat split; auto; apply in_cons'; auto. }
  destruct (L1_T28 x' y' P) as [P'[]]; auto.
  destruct H31 as [?[]]. pose proof H34 as HL.
  destruct H34 as [?[]].
  exists P'. destruct H as [H']. split.
  - split. destruct H31 as [f1]. exists f1. intros.
    apply H31. apply remove_inc. auto. 
    split; intros.
    eapply (noteq_remove) with (P1:=P2'); eauto.
    eapply remove_Cong with (P1:=P2) (P1':=P2'); eauto.
  - intros P'' [?[]].
    assert(forall Q, In Q ((@gr_fun x)++[P]) -> P2 <> Q).
    { intros. apply in_app_or' in H40 as []. apply H9; auto. subst Q. IST.  }
    assert(forall A B C, In A ((@gr_fun x)++[P]) -> In B ((@gr_fun x)++[P]) ->
    In C ((@gr_fun x)++[P]) -> Cof A B C P2).
    { intros. apply in_app_or' in H41,H42,H43. 
      destruct H41,H42,H43; exists f; repeat split; try subst C0; 
      try subst A0; try subst B0; auto. }
    assert(exists A B, In A ((@gr_fun x)++[P]) /\
    In B ((@gr_fun x)++[P]) /\ A <> B /\ ColH A B P2).
    { exists A,B. repeat split; auto; apply in_or_app; auto. }
    assert(exists A B C, In A ((@gr_fun x)++[P]) /\ In B ((@gr_fun x)++[P]) /\
    In C ((@gr_fun x)++[P]) /\ ~ ColH A B C).
    { exists A,B,C. repeat split; auto; apply in_or_app; auto. }
    set (add_graph x P H0 H1) as x''.
    set (Build_graph_f ((@gr_fun y)++[P'']) H37 H38) as y''.
    assert(CongH_gf x'' y''). { red. auto. }
    destruct (L1_T28 x'' y'' P2) as [P2''[]]; auto.
    destruct H45 as [?[]].
    pose proof H48 as H48'. apply remove_Cong in H48.
    assert(P2'=P2''). { apply H23. 
    split; intros.  destruct H45 as [f1]. exists f1.
    intros. apply H45. apply remove_inc with (P':=P''). auto. 
    split; auto. intros. eapply (noteq_remove) with (P1:=P''); eauto. }
    subst P2''. apply H32. split. 
    apply In_nth with (d:=dP) in H2,H3,H4.
    destruct H2 as [m0[]]. destruct H3 as [m1[]].
    destruct H4 as [m2[]]. 
    set (nth m0 (@gr_fun y) dP) as A'.
    set (nth m1 (@gr_fun y) dP) as B'.
    set (nth m2 (@gr_fun y) dP) as C'.
    assert(In A' (@gr_fun y) /\ In B' (@gr_fun y) /\ In C' (@gr_fun y)) as [?[]].
    { repeat split; apply nth_In; rewrite <- H'; auto. }
    assert( Cof A' B' C' P'' /\ Cof A' B' C' P2') as [].
    { intros. split. destruct H37 as [f1 H37].
      exists f1. repeat split; apply H37; 
      try apply in_elt; apply in_or_app; auto. 
      destruct H22 as [f1 H22].
      exists f1. repeat split; apply H22; 
      try apply in_elt; apply in_or_app; auto. }
   destruct H55, H56.
   assert(~ColH A' B' C').
   { destruct H. pose proof H5' as H5''. 
     rewrite <- H49, <- H50,<- H51 in H5'. apply not_ColH in H5'.
     apply (Cong_uncolh A B C); auto;
     try (repeat split; apply gr_noteq; try rewrite <- H'; auto; IST); 
     try rewrite <- H49; try rewrite <- H50; 
     try rewrite <- H51; apply H; auto; IST. }
   apply Incid_4_1 in H57 as [f0[]].
   assert(f0=x0 /\ f0=x1) as []. { split; apply H58; tauto. }
   subst x0. subst x1.
   exists f0. intros. apply in_app_or' in H59 as [].
   apply in_app_or' in H59 as [].
   pose proof (@gr_Cof y) as [f1].
   assert(f0=f1). { apply H58; repeat split; apply H60; auto. }
   subst f0. apply H60. auto. subst A'0; tauto. subst A'0; tauto.
   apply exc_Cong in H48'. split; auto.
   intros. apply noteq_exc; auto. 
Qed.



Lemma L3_T28: forall x y P, CongH_gf x y -> 
  (forall A B C, In A (@gr_fun x) -> In B (@gr_fun x) ->
  In C (@gr_fun x) -> Cof A B C P) -> 
  (forall Q, In Q (@gr_fun x) -> P<>Q) -> 
  (exists A B C,
  In A (@gr_fun x) /\ In B (@gr_fun x) /\ In C (@gr_fun x) /\
  ~ ColH A B C) ->
  (forall A B, In A (@gr_fun x) -> In B (@gr_fun x) -> A<>B
   -> ~ ColH A B P) ->
  exists! P' , (exists f, forall A', In A' ((@gr_fun y)++[P']) -> Incid_P_F A' f) /\
  (forall n m, n<>m -> n<length ((@gr_fun y)++[P']) -> m < length ((@gr_fun y)++[P'])-> 
  nth n ((@gr_fun y)++[P']) dP <> nth m ((@gr_fun y)++[P']) dP) /\ 
  CongH_L ((@gr_fun x)++[P]) ((@gr_fun y)++[P']).
Proof.
  intros. pose proof H2 as H2'. 
  destruct H2 as [A[B[C[?[?[]]]]]].
  assert(Cof A B C P). { apply H0; auto. } 
  assert(~ColH A B P). { apply H3; auto. 
  apply not_ColH in H6. tauto. }
  apply exists_He in H7 as [P1[]]; auto.
  destruct H9 as []. pose proof H9 as H9'.
  apply Incid_1 in H9 as [l[]].
  assert(Heteromeral_L P P1 l). { apply H10; tauto. }
  destruct H12 as [?[]].
  destruct H14 as [P2[]].
  assert(ColH A B P2). { exists l; tauto. }
  apply BetH_1_1 in H15.
  assert(A<>C) as Hneq. { apply not_ColH in H6. tauto. } 
  assert(P1<>P) as Hneq'. 
  { intro. subst P1. elim (H3 A C); auto. }
  destruct (classic (In P1 (@gr_fun x))).
  - assert(forall Q, In Q (@gr_fun x) -> P2 <> Q).
    { intros. intro. subst Q. elim (H3 P1 P2); auto. IST. ColH_P. }
    eapply (L3_T28' x y P P1 P2 A B C); eauto. ColH_P.
  - assert(forall Q, In Q (@gr_fun x) -> P1 <> Q).
    { intros. intro. subst Q. tauto. }
    destruct (classic (In P2 (@gr_fun x))).
    + eapply (L3_T28' x y P P2 P1 A C B); eauto. n_ColH_P. 
    + assert(forall Q, In Q (@gr_fun x) -> P2 <> Q).
      { intros. intro. subst Q. tauto. }
      pose proof (@gr_Cof x) as [f].
      pose proof H6 as H5'.
      apply Incid_4_1 in H6 as [f1[]].
      assert(f1=f). { apply H22. auto. }
      subst f1. 
      assert(Incid_P_F P2 f). {apply (ColH_F A B); auto. }
      assert(Incid_P_F P1 f). { apply (ColH_F A C); auto. }
      assert(Incid_P_F P f). {
      apply (ColH_F P1 P2); auto. IST. ColH_P. } 
      assert(forall A B C, In A (@gr_fun x) -> In B (@gr_fun x) ->
      In C (@gr_fun x) -> Cof A B C P1).
      { intros. exists f. repeat split; auto. }
      assert(exists A B, In A (@gr_fun x) /\
      In B (@gr_fun x) /\ A <> B /\ ColH A B P1).
      { exists A,C. auto. }
      destruct (L1_T28 x y P1) as [P1'[]]; auto.
      destruct H28 as [?[]].
      set (add_graph x P1 H26 H18) as x'.
      set (Build_graph_f ((@gr_fun y)++[P1']) H28 H30) as y'.
      assert(CongH_gf x' y'). { red. auto. }
      assert((forall A B C, In A (@gr_fun x') -> In B (@gr_fun x') -> 
      In C (@gr_fun x') -> Cof A B C P2)).
      { intros. exists f. repeat split; auto; 
        apply (Cof_in (@gr_fun x) P1); eauto. }
       assert (forall Q, In Q (@gr_fun x') -> P2 <> Q).
      { intros. apply (noteq_in (@gr_fun x) P1); auto. IST. }
      assert(exists A B, In A (@gr_fun x') /\ In B (@gr_fun x') /\ 
      A <> B /\ ColH A B P2).
      { exists A, B. repeat split; auto; apply in_or_app; auto. }
      assert (exists A B C, In A (@gr_fun x') /\ In B (@gr_fun x') /\ 
      In C (@gr_fun x') /\ ~ ColH A B C).
      { exists A,B,C. repeat split; auto; apply in_or_app; auto. }
      destruct (L1_T28 x' y' P2) as [P2'[]]; auto.
      destruct H37 as [?[]].
      set (add_graph x' P2 H33 H34) as x''.
      set (Build_graph_f ((@gr_fun y')++[P2']) H37 H39) as y''.
      assert(CongH_gf x'' y''). { red. auto. }
      assert((forall A B C, In A (@gr_fun x'') -> In B (@gr_fun x'') -> 
      In C (@gr_fun x'') -> Cof A B C P)).
      { intros. exists f. repeat split; auto;
        apply (Cof_in (@gr_fun x') P2); auto;
        intros; apply (Cof_in (@gr_fun x) P1); auto. }
      assert (forall Q, In Q (@gr_fun x'') -> P <> Q).
      { intros. apply (noteq_in (@gr_fun x') P2); auto.
        IST. intros. apply (noteq_in (@gr_fun x) P1); auto. } 
      assert(exists A B, In A (@gr_fun x'') /\ In B (@gr_fun x'') /\ 
      A <> B /\ ColH A B P).
      { exists P1, P2. repeat split; auto; try ColH_P; try apply in_eq'.
        apply in_cons'. apply in_eq'. IST. }
      assert (exists A B C, In A (@gr_fun x'') /\ In B (@gr_fun x'') /\ 
      In C (@gr_fun x'') /\ ~ ColH A B C).
      { exists A,B,C. repeat split; auto; 
        apply in_cons'; apply in_cons'; auto. }
      destruct (L1_T28 x'' y'' P) as [P'[]]; auto. 
      destruct H46 as [?[]].
      exists P'. split.
      * split. destruct H46 as [f1]. exists f1. intros.
        apply H46. apply remove_inc,remove_inc. auto. 
        split; intros.
        eapply (noteq_remove) with (P1:=P1'); eauto.
        intros.
        eapply (noteq_remove) with (P1:=P2'); eauto.
        eapply remove_Cong with (P1:=P1) (P1':=P1'); eauto.
        eapply remove_Cong with (P1:=P2) (P1':=P2'); eauto.
      * intros P'' [?[]].
        assert(forall Q, In Q ((@gr_fun x)++[P]) -> P1 <> Q).
        { intros. apply (noteq_in (@gr_fun x) P); auto. } 
        assert(forall A B C, In A ((@gr_fun x)++[P]) -> 
        In B ((@gr_fun x)++[P]) ->
        In C ((@gr_fun x)++[P]) -> Cof A B C P1).
        { intros. exists f. repeat split; auto; 
          apply (Cof_in (@gr_fun x) P); auto. }
       assert(exists A B, In A ((@gr_fun x)++[P]) /\
       In B ((@gr_fun x)++[P]) /\ A <> B /\ ColH A B P1).
       { exists A,C. repeat split; auto; apply in_or_app; auto. }
       assert(exists A B C, In A ((@gr_fun x)++[P]) /\ In B ((@gr_fun x)++[P]) /\
       In C ((@gr_fun x)++[P]) /\ ~ ColH A B C).
       { exists A,B,C. repeat split; auto; apply in_or_app; auto. }
       set (add_graph x P H0 H1) as xp.
       set (Build_graph_f ((@gr_fun y)++[P'']) H50 H51) as yp.
       assert(CongH_gf xp yp). { red. auto. }
       destruct (L1_T28 xp yp P1) as [P1''[]]; auto.
       destruct H58 as [?[]].
       assert(P1'=P1''). { apply H29. split. destruct H58 as [f1].
       exists f1. intros. apply H58. eapply remove_inc; eauto.
       split. intros. apply noteq_remove with (P1:=P''); auto.
       apply remove_Cong in H61. auto. } subst P1''.
       apply exc_Cong in H61.
       assert( forall Q, In Q ((@gr_fun x) ++ [P1]) -> P <> Q).
       { intros. apply (noteq_in (@gr_fun x) P1); auto. }
       assert (forall A B C ,
       In A ((@gr_fun x) ++ [P1]) -> In B ((@gr_fun x) ++ [P1]) -> 
       In C ((@gr_fun x) ++ [P1]) -> Cof A B C P).
       { intros. exists f. repeat split; auto;
         apply (Cof_in (@gr_fun x) P1); auto. }   
      assert(forall n m : nat,
      n <> m ->
      n < length ((@gr_fun y')++[P'']) ->
      m < length ((@gr_fun y')++[P'']) ->
      nth n ((@gr_fun y') ++ [P'']) dP <> nth m ((@gr_fun y') ++ [P'']) dP).
      { intros. apply noteq_exc; auto. }
     assert ( exists f, forall A', In A' ((@gr_fun y')++[P'']) -> Incid_P_F A' f).
     { destruct H58 as [f1]. exists f1. intros. apply H58; apply exc_in; auto. }   
      set (add_graph x' P H63 H62) as xp'.
      set (Build_graph_f (((@gr_fun y)++ [P1'])++[P'']) H65 H64) as yp'.
      assert(CongH_gf xp' yp'). { red. auto. }
      assert(forall Q, In Q (@gr_fun xp') -> P2 <> Q).
      { intros. apply (noteq_in (@gr_fun x') P); auto. IST. } 
        assert(forall A B C, In A ((@gr_fun x')++[P]) -> 
        In B ((@gr_fun x')++[P]) ->
        In C ((@gr_fun x')++[P]) -> Cof A B C P2).
        { intros. exists f. repeat split; auto;
          apply (Cof_in (@gr_fun x') P); auto;
          apply (Cof_in (@gr_fun x) P1); auto. }
       assert(exists A B, In A ((@gr_fun x')++[P]) /\
       In B ((@gr_fun x')++[P]) /\ A <> B /\ ColH A B P2).
       { exists A,B. repeat split; auto; apply in_cons';
         apply in_cons'; auto. }
       assert(exists A B C, In A ((@gr_fun x')++[P]) /\ In B ((@gr_fun x')++[P]) /\
       In C ((@gr_fun x')++[P]) /\ ~ ColH A B C).
       { exists A,B,C. repeat split; auto; apply in_cons',in_cons'; auto. }
       destruct (L1_T28 xp' yp' P2) as [P2''[]]; auto. destruct H71 as [?[]].
       assert(P2'=P2''). { apply H38. split. destruct H71 as [f1].
       exists f1. intros. apply H71. eapply remove_inc; eauto.
       split. intros. apply noteq_remove with (P1:=P''); auto.
       apply remove_Cong in H74. auto. } subst P2''.
       apply H47. split. destruct H71 as [f1].
       exists f1. intros. apply H71. apply exc_in; auto.
       split. intros. apply noteq_exc with (P1:=P''); auto.
       apply exc_Cong in H74. auto.
Qed.

Theorem Theorem28_1 : forall x y P, CongH_gf x y -> 
  (forall A B C, In A (@gr_fun x) -> In B (@gr_fun x) ->
  In C (@gr_fun x) -> Cof A B C P) -> 
  (forall Q, In Q (@gr_fun x) -> P<>Q) ->
  exists P', (exists f, forall A', In A' ((@gr_fun y)++[P']) -> Incid_P_F A' f) /\
  (forall n m, n<>m -> n<length ((@gr_fun y)++[P']) -> m < length ((@gr_fun y)++[P'])-> 
  nth n ((@gr_fun y)++[P']) dP <> nth m ((@gr_fun y)++[P']) dP) /\ 
  CongH_L ((@gr_fun x)++[P]) ((@gr_fun y)++[P']).
Proof.
  intros. destruct (classic ((exists A B, In A (@gr_fun x) /\ In B (@gr_fun x) 
  /\ A<>B /\ ColH A B P ))).
  - apply (L1_T28 x y P) in H2 as [P'[]]; auto.
    exists P'. auto.
  - destruct (classic (exists A B C,
    In A (@gr_fun x) /\ In B (@gr_fun x) /\ In C (@gr_fun x) /\
    ~ ColH A B C)). 
    + eapply (L3_T28 x y P) in H3 as [P'[]]; auto.
      exists P'. auto. intros. intro. destruct H2. 
      exists A, B. tauto.
    + apply (L2_T28 x y P); auto; intros.
      apply not_not. intro. apply H3. exists A,B,C. auto.
      intro. apply H2. exists A,B. auto.
Qed.

Theorem Theorem28_2 : forall x y P, CongH_gf x y -> 
  (forall A B C, In A (@gr_fun x) -> In B (@gr_fun x) ->
  In C (@gr_fun x) -> Cof A B C P) -> 
  (forall Q, In Q (@gr_fun x) -> P<>Q) ->
  (exists A B C, In A (@gr_fun x) /\ In B (@gr_fun x) /\ In C (@gr_fun x) /\
  ~ ColH A B C) ->
  exists! P' , (exists f, forall A', In A' ((@gr_fun y)++[P']) -> Incid_P_F A' f) /\
  (forall n m, n<>m -> n<length ((@gr_fun y)++[P']) -> m < length ((@gr_fun y)++[P'])-> 
  nth n ((@gr_fun y)++[P']) dP <> nth m ((@gr_fun y)++[P']) dP) /\ 
  CongH_L ((@gr_fun x)++[P]) ((@gr_fun y)++[P']).
Proof.
  intros. destruct (classic ((exists A B, In A (@gr_fun x) /\ In B (@gr_fun x) 
  /\ A<>B /\ ColH A B P ))).
  - apply (L1_T28 x y P); auto. 
  - apply (L3_T28 x y P); auto. 
    intros. intro. destruct H3. 
    exists A, B. tauto.
Qed.


  