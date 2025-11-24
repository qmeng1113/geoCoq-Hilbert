Require Export Order.

(* C D两点在AB所在直线的同侧 *)
Definition Ipsilateral_S A B C D := 
   A<>B /\ forall l, Incid A l -> Incid B l 
   -> Ipsilateral_L C D l.

Definition Heteromeral_S A B C D :=  
  A<>B /\ forall l, Incid A l -> Incid B l -> 
  cut l C D.
 
Lemma exc_Heteromeral_S : forall A B C D, 
  Heteromeral_S A B C D -> 
  Heteromeral_S A B D C.
Proof.
  intros. destruct H. split; intros; 
  try apply exc_cut; auto.
Qed.

Lemma exc_Heteromeral_S' : forall A B C D, 
  Heteromeral_S A B C D -> 
  Heteromeral_S B A C D.
Proof.
  intros. red. destruct H; auto.
Qed.

Lemma exc_Ipsilateral_S : forall A B C D, 
  Ipsilateral_S A B C D -> Ipsilateral_S A B D C.
Proof.
  intros. destruct H. split; intros; 
  try apply exc_Ipsilateral_L; auto.
Qed.

Lemma exc_Ipsilateral_S' : forall A B C D, 
  Ipsilateral_S A B C D -> Ipsilateral_S B A C D.
Proof.
  intros. destruct H. split; auto.
Qed.

Lemma Heteromeral_S_notline : forall A B C D, 
  Heteromeral_S A B C D ->
  ~ ColH A B C /\ ~ ColH A B D.
Proof.
  intros. destruct H.
  destruct (Incid_1 A B) as [l []]; auto.
  assert(cut l C D) as [?[]].
  { apply H0; tauto. }
  split; eapply unColH_t; eauto; tauto.
Qed.  


Lemma Ipsilateral_S_notline : forall A B C D, 
  Ipsilateral_S A B C D ->
  ~ ColH A B C /\ ~ ColH A B D.
Proof.
  intros. destruct H. pose proof H.
  apply Incid_1 in H as [l []].
  assert(Ipsilateral_L C D l).
  { apply H0; tauto. }
  apply Ipsilateral_L_notcut in H3.
  split; apply unColH_t with (l := l); tauto.
Qed.  

Lemma different_Ipsilateral_S : forall A B C D,
  Ipsilateral_S A B C D -> A<>C /\ B<>C /\ A<>D /\ B<>D.
Proof.
  intros. apply Ipsilateral_S_notline in H as [].
  apply not_ColH in H,H0. tauto.
Qed.

Lemma different_Heteromeral_S : forall A B C D,
  Heteromeral_S A B C D -> A<>C /\ B<>C /\ A<>D /\ B<>D.
Proof.
  intros. apply Heteromeral_S_notline in H as [].
  apply not_ColH in H,H0. tauto.
Qed.


Lemma Heteromeral_S_differ : forall A B C D,
   Heteromeral_S A B C D -> C<>D.
Proof.
  intros. destruct H. 
  apply Incid_1 in H as [l[]].
  assert(cut l C D).
  { apply H0; tauto. }
  apply cut_diff in H2; auto.
Qed.
 
Lemma SamePoint_Ipsilateral_S : forall A B C, 
  ~ ColH A B C -> Ipsilateral_S A B C C.
Proof. 
  intros. pose proof H. 
  apply not_ColH in H as [].
  split; auto. intros. 
  apply SamePoint_Ipsilateral_L. 
  intro. apply H0. exists l; tauto. 
Qed.

Lemma Heteromeral_S_ColH : forall A B C D,
   Heteromeral_S A B C D -> ColH C A D -> BetH C A D.
Proof.
  intros. destruct H.
  apply Incid_1 in H as [l[]].
  assert(Heteromeral_L C D l).
  { apply H1; tauto. }
  destruct H3 as [H3[]].
  destruct H5 as[I[]].
  destruct (classic(A=I)).
  - subst. auto.
  - pose proof H6. 
    apply BetH_1_2 in H6. 
    apply BetH_1_1 in H8. destruct H0,H8.
    apply (line_eq C D x x0) in H6; try tauto. subst. 
    apply (line_eq A I l x0) in H7; try tauto.
    subst. tauto. 
Qed.


Lemma Heteromeral_S_ComPoint : forall A B C D P,
   Heteromeral_S A B P C -> 
   Heteromeral_S A B P D -> 
   Ipsilateral_S A B C D.
Proof.
  intros. destruct H,H0.
  split; auto. intros.
  exists P. split; apply exc_cut.
  apply H1; auto. apply H2; auto.
Qed.


Lemma Ipsilateral_Heteromeral_S : forall A B C C' C'', 
  Ipsilateral_S A B C' C -> 
  Heteromeral_S A B C'' C -> 
  Heteromeral_S A B C' C''.
Proof.
  intros. destruct H,H0. split; intros; auto.
  eapply Theorem8_1; eauto.
  apply H2; auto. 
Qed.
 
Lemma Ipsilateral_S_ComPoint : forall A B C D P, 
  Ipsilateral_S A B C P -> 
  Ipsilateral_S A B D P -> 
  Ipsilateral_S A B C D.
Proof.
  intros. destruct H,H0.
  split; auto. intros. 
  eapply Theorem8_3; eauto.
Qed.

Lemma BetH_Heteromeral_S : forall A B C D, 
  ~ ColH A B C -> BetH C A D -> Heteromeral_S A B C D.
Proof.
  intros. (* pose proof H. 
  apply not_ColH in H1 as [H1'[]]. *)
  split. apply not_ColH in H. tauto.
  intros. split. intro.
  apply H; exists l; tauto. split.
  - intro. pose proof H0. 
    apply BetH_1_1 in H4 as []. 
    apply BetH_diff23 in H0.
    apply (line_eq A D l x) in H0; auto; try tauto.
    subst. apply H. exists x; tauto.
  - exists A; tauto.
Qed.

Lemma Heteromeral_S_BetH : forall A B C D,
  Heteromeral_S A B C D -> ColH B C D -> BetH C B D.
Proof.
  intros. destruct H.
  apply Incid_1 in H as [l[]].
  assert(Heteromeral_L C D l).
  { apply H1; tauto. }
  destruct H3 as [H3A[H3B[X[]]]].
  destruct (classic(X=B)).
  - subst. auto.
  - pose proof H4. apply BetH_1_2 in H6.
    apply BetH_1_1 in H4. destruct H4,H0. 
    apply (line_eq C D x x0) in H6; try tauto.
    subst. apply (line_eq X B l x0) in H5; try tauto.
    subst; tauto.
Qed.

Lemma not_Heteromeral_Ipsilateral_S : forall A B C D,
  Heteromeral_S A B C D -> ~ Ipsilateral_S A B C D.
Proof.
  intros. intro.
  destruct H,H0.
  apply Incid_1 in H as [l[]].
  assert(cut l C D). 
  { apply H1; tauto. }
  assert(Ipsilateral_L C D l). 
  { apply H2; tauto. }
  apply Ipsilateral_L_notcut in H5. tauto.
Qed.

Lemma not_Ipsilateral_Heteromeral_S : forall A B C D,
  Ipsilateral_S A B C D -> ~ Heteromeral_S A B C D.
Proof.
  intros. intro. 
  apply not_Heteromeral_Ipsilateral_S in H0.
  tauto.
Qed.

Lemma Ipsilateral_S_P : forall A B C D, 
  Ipsilateral_S A B C D -> ColH D B C -> Ipsilateral_P C D B.
Proof.
  intros. pose proof H.
  apply different_Ipsilateral_S in H.
  destruct H as [H' [H[]]].
  repeat(split; auto).
  ColH_P. intro. destruct H1.
  apply Incid_1 in H1 as [l[]].
  assert(Ipsilateral_L C D l). 
  { apply H5; tauto. }
  apply Ipsilateral_L_notcut in H7.
  destruct H7,H8. apply H9.
  repeat(split; auto). exists B; tauto. 
Qed.

Lemma Ipsilateral_P_S : forall A B C C', ~ ColH A B C ->
  Ipsilateral_P C C' B -> Ipsilateral_S A B C C'.
Proof.
  intros. pose proof H.
  apply not_ColH in H. split. tauto.
  intros. pose proof H1 as H1'.
  pose proof H0 as H0'. 
  destruct H0 as [H0A[H0B[]]].
  apply Incid_4_1 in H1 as [f[]].
  apply Ip_L with (f := f); auto.
  repeat split; try tauto.
  apply (ColH_F B C); try tauto. ColH_P.
  apply (Incid_6 l f A B); auto; try tauto.
  intro. apply H1'. exists l; auto.
  intro. destruct H0,H0.
  apply (line_eq C' B x l) in H0B; try tauto.
  subst. apply H1'. exists l. tauto.
  intro. destruct H6 as [H6[]].
  destruct H8 as [I[]].
  destruct (classic (C=C')). 
  apply BetH_1_2 in H9; tauto.
  destruct (classic (I=B)).
  - subst. tauto.
  - apply (unColH_t I B C l) in H11; try tauto.
    assert(~ ColH B C' I /\ ~ ColH C C' I).
    { apply ColH_n_ColH; auto. n_ColH_P.
      ColH_P. }
    destruct H12. apply BetH_1_1 in H9.
    apply H13. ColH_P.
Qed.

Lemma BetH_Ipsilateral_L' : forall l A B C, 
  Ipsilateral_L A C l ->
  BetH A B C -> Ipsilateral_L A B l.
Proof.
  intros. pose proof H.
  pose proof (Ipl_Cof A C l H) as [f].
  apply Ip_L with f.
  apply Ipsilateral_L_notcut in H.
  apply Ipsilateral_L_notcut in H1.
  destruct H as [H[]].
  repeat split; try tauto.
  - pose proof H0. 
    apply BetH_1_1 in H0.
    apply BetH_1_2 in H5.
    eapply ColH_F; eauto; try tauto. ColH_P.
  - intro. apply H4. repeat (split; auto).
    exists B. auto.
  - intro. destruct H5 as [H5[]].
    destruct H7 as [I[]].
    apply (lem2_T5 A I B C) in H8; auto.
    destruct H8. apply H4. 
    repeat (split; auto).
    exists I. auto. 
Qed.


Lemma BetH_Ipsilateral_L : forall l A B C D, 
  Ipsilateral_L A B l -> Ipsilateral_L A C l -> 
  BetH B D C -> Ipsilateral_L A D l.
Proof.
  intros. apply exc_Ipsilateral_L in H.
  apply exc_Ipsilateral_L in H0.
  pose proof (Theorem8_3 l B C A H H0).
  pose proof (BetH_Ipsilateral_L' l B D C H2 H1).
  apply exc_Ipsilateral_L in H3. 
  apply exc_Ipsilateral_L in H. 
  apply (Theorem8_3 l A D B); auto.
Qed.

Lemma BetH_Ipsilateral_S : forall A O B C D P, 
  Ipsilateral_S O A B C -> Ipsilateral_S O A B D
  -> BetH C P D -> Ipsilateral_S O A B P.
Proof.
  intros. destruct H, H0. 
  split; auto. intros.
  apply (BetH_Ipsilateral_L l B C D P); auto.
Qed.

Lemma BetH_Ipsilateral_S' : forall A B C C' D, 
  Ipsilateral_S A B C C' -> BetH A B D -> 
  Ipsilateral_S B D C C'.
Proof.
  intros. destruct H.
  apply Incid_1 in H as [l[]]. 
  assert(Ipsilateral_L C C' l).
  { apply H1; tauto. } 
  pose proof H0. 
  apply BetH_diff_P in H4. split. tauto.
  intros. apply BetH_1_1 in H0 as []. 
  assert(l=x). { apply H2; tauto. } 
  subst. destruct H4 as [H4'[]]. 
  apply (line_eq B D x l0) in H7; try tauto.
  subst. auto.
Qed.

Lemma Ipsilateral_P_Heteromeral_S : forall A B C D C' D', 
  Heteromeral_S A B C D -> Ipsilateral_P C C' B ->
  Ipsilateral_P D D' B -> Heteromeral_S A B C' D'.
Proof.
  intros. split. 
  - red in H. tauto. 
  - intros. pose proof H. 
    apply Heteromeral_S_notline in H as []; auto.
    pose proof (Ipsilateral_P_S A B C C' H H0).
    pose proof (Ipsilateral_P_S A B D D' H5 H1).
    apply exc_Ipsilateral_S in H7; auto.
    assert(Heteromeral_S A B D' C).
    { eapply Ipsilateral_Heteromeral_S; eauto. }
    apply exc_Ipsilateral_S in H6.
    assert(Heteromeral_S A B C' D').
    { eapply Ipsilateral_Heteromeral_S; eauto. }
    apply H9; auto.
Qed. 

Lemma Ipsilateral_P_Ipsilateral_S : forall A B C D C' D', 
  Ipsilateral_S A B C D -> Ipsilateral_P C C' B -> 
  Ipsilateral_P D D' B -> Ipsilateral_S A B C' D'.
Proof.
  intros. pose proof H. 
  apply Ipsilateral_S_notline in H2 as [H2 H2'].
  pose proof (Ipsilateral_P_S A B C C' H2 H0).
  pose proof (Ipsilateral_P_S A B D D' H2' H1).
  apply exc_Ipsilateral_S in H. 
  apply exc_Ipsilateral_S in H3.
  pose proof (Ipsilateral_S_ComPoint A B D C' C H H3).
  apply exc_Ipsilateral_S in H4. 
  apply exc_Ipsilateral_S in H5.
  eapply Ipsilateral_S_ComPoint; eauto.
Qed.

Lemma Ipsilateral_P_Ipsilateral_S' : forall A B C D C', 
  Ipsilateral_S A B C D -> Ipsilateral_P C C' B -> 
  Ipsilateral_S A B C' D.
Proof.
  intros. assert(D<>B). 
  { apply different_Ipsilateral_S in H.
    destruct H as [H[H1[]]]. auto. }
  apply SamePoint_Ipsilateral_P in H1.
  eapply Ipsilateral_P_Ipsilateral_S; eauto.
Qed.


Lemma Ipsilateral_S_ColH : forall A B C D E, 
  Ipsilateral_S A B C D -> A<>E -> 
  ColH A B E -> Ipsilateral_S A E C D.
Proof.
  intros. red in H. destruct H. red. 
  split; auto. intros. destruct H1.
  apply (line_eq A E l x) in H0; auto; try tauto.
  apply H2; rewrite H0; tauto.
Qed.

Lemma Heteromeral_S_ColH' : forall A B C D E, 
  Heteromeral_S A B C D -> A<>E -> 
  ColH A B E -> Heteromeral_S A E C D.
Proof.
  intros. destruct H.
  split; auto.
  intros. apply H2; auto.
  apply Incid_1 in H0 as [l0[]].
  assert(l0=l). { apply H5. tauto. }
  destruct H1. assert(l0=x).
  { apply H5. tauto. }
  subst. tauto.
Qed.

Lemma Four_Point : forall A B C D, 
  Cof A B C D -> ~ ColH A B C ->
  Ipsilateral_S A B C D \/ ColH A B D \/ 
  Heteromeral_S A B C D.
Proof.
  intros. pose proof H0 as H'. 
  apply not_ColH  in H0. destruct H0.
  pose proof H0. apply Incid_1 in H0 as [l[H'']].
  destruct (classic(cut l C D)).
  - right. right. split; auto. intros.
    assert(l=l0). { apply H0; tauto. }
    subst. auto.
  - destruct (classic(ColH A B D)); auto.
    left. split; auto. intros.
    assert(l=l0). { apply H0; tauto. }
    subst. destruct H as [f].
    apply Ip_L with f.
    repeat split; try tauto.
    eapply Incid_6; eauto; try tauto.
    intro. apply H'.
    exists l0. tauto.
    intro. apply H4.
    exists l0. tauto.
Qed.

Lemma Is_or_He : forall A B C D, 
  Cof A B C D -> ~ ColH A B C ->
   ~ ColH A B D -> Ipsilateral_S A B C D \/ 
  Heteromeral_S A B C D.
Proof.
  intros. apply Four_Point in H; auto. tauto.
Qed.

Lemma notIs_He : forall A B C D,
   Cof A B C D -> ~ ColH A B C ->
   ~ ColH A B D -> ~ Ipsilateral_S A B C D -> 
  Heteromeral_S A B C D.
Proof.
  intros. apply Is_or_He in H; auto. tauto. 
Qed.

Lemma notHe_Is : forall A B C D,
  Cof A B C D -> ~ ColH A B C ->
  ~ ColH A B D -> ~ Heteromeral_S A B C D ->
  Ipsilateral_S A B C D.
Proof.
  intros. apply Is_or_He in H; auto. tauto. 
Qed.

Lemma Point_Heteromeral_S : forall A B C, ~ ColH A B C -> 
  exists C', Heteromeral_S A B C C'.
Proof.
  intros. pose proof H. 
  apply not_ColH in H as [H []].
  assert (C<>A). { auto. } 
  apply BetH_2 in H3 as [P]. 
  exists P. split; auto. 
  intros. repeat split. 
  - intro. destruct H0. exists l; auto.
  - intro. pose proof H3. 
    apply BetH_diff23 in H7.
    apply BetH_1_1 in H3 as [l0].
    apply (line_eq A P l l0) in H7; try tauto.
    subst. destruct H0. exists l0; tauto.
  - exists A; auto.
Qed.


Lemma Ips_Cof : forall A B C D, 
  Ipsilateral_S A B C D -> Cof A B C D.
Proof.
  intros. destruct H as [].
  pose proof H.
  apply Incid_1 in H as [l[]].
  assert(Ipsilateral_L C D l).
  { apply H0; tauto. }
  apply Ipl_Cof in H3 as [f[H3[]]].
  exists f. repeat (split; auto);
  apply H5; tauto.
Qed.

Lemma Hes_Cof : forall A B C D, 
  Heteromeral_S A B C D -> Cof A B C D.
Proof.
  intros. destruct H.
  pose proof H. apply Incid_1 in H as [l[]].
  destruct H. pose proof H. 
  apply H0 in H; auto.
  apply cut_cof in H as [f[H[]]].
  exists f. repeat (split; auto).
Qed.

