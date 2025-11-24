Require Export Cong.
Require Export Ip_He.

(* 点A'在角AOB内 *)
Definition InAngle_Point A O B A' := 
  Ipsilateral_S O A B A' /\ Ipsilateral_S O B A A'.

(* 点A'在角AOB外 *)
Definition OutAngle_Point A O B A' := 
  Heteromeral_S O B A A' \/ Heteromeral_S O A B A'. 

Lemma Ipsilateral_P_InAngle: forall A O B A' B' P, 
  InAngle_Point A O B P -> Ipsilateral_P A A' O -> 
  Ipsilateral_P B B' O -> InAngle_Point A' O B' P.
Proof.
  intros. destruct H as []. split.
  apply exc_Ipsilateral_S' in H.
  apply (Ipsilateral_P_Ipsilateral_S' A O B P B') in H; auto.
  apply exc_Ipsilateral_S' in H. 
  destruct H0 as [H0[H3[]]]; auto.
  apply Ipsilateral_S_ColH with (E:=A') in H;
  auto. ColH_P. 
  apply exc_Ipsilateral_S' in H2.
  apply (Ipsilateral_P_Ipsilateral_S' B O A P A') in H2; auto.
  apply exc_Ipsilateral_S' in H2. 
  destruct H1 as [H1[H3[]]]; auto.
  apply Ipsilateral_S_ColH with (E:=B') in H2;
  auto. ColH_P.
Qed. 
  

Lemma Ipsilateral_P_OutAngle: forall A O B A' B' P, 
  OutAngle_Point A O B P -> Ipsilateral_P A A' O -> 
  Ipsilateral_P B B' O -> OutAngle_Point A' O B' P.
Proof.
  intros. destruct H.
  - left. apply exc_Heteromeral_S' in H.
    apply (Ipsilateral_P_Heteromeral_S B O A P A' P) in H; auto.
    apply exc_Heteromeral_S' in H. 
    destruct H1 as [H1[H2[]]].
    apply Heteromeral_S_ColH' with (E:=B')in H; auto. ColH_P.
    apply different_Heteromeral_S in H.
    apply SamePoint_Ipsilateral_P. IST.
  - right. apply exc_Heteromeral_S' in H.
    apply (Ipsilateral_P_Heteromeral_S A O B P B' P) in H; auto.
    apply exc_Heteromeral_S' in H.
    destruct H0 as [H0[H2[]]].
    apply Heteromeral_S_ColH' with (E:=A')in H; auto. ColH_P.
    apply different_Heteromeral_S in H.
    apply SamePoint_Ipsilateral_P. IST.
Qed.


Lemma OutAngle_not_In : forall A O B A',
  OutAngle_Point A O B A' -> ~ InAngle_Point A O B A'.
Proof.
  intros. intro. red in H0. destruct H; 
  apply not_Heteromeral_Ipsilateral_S in H; tauto.
Qed. 

Lemma InAngle_not_Out : forall A O B A', 
  InAngle_Point A O B A' -> ~ OutAngle_Point A O B A'.
Proof.
  intros. intro. apply OutAngle_not_In in H0; tauto.
Qed.

Lemma InAngle_unColH : forall A O B C, 
  InAngle_Point A O B C -> ~ ColH A O B.
Proof.
  intros. destruct H. 
  apply Ipsilateral_S_notline in H as []. n_ColH_P.
Qed.

Lemma InAngle_diff : forall A O B C, InAngle_Point A O B C
  -> A<>O /\ B<>O.
Proof.
  intros. apply InAngle_unColH in H.
  apply not_ColH in H. split. tauto. IST.
Qed.
  
Lemma InAngle_exc : forall A O B C, InAngle_Point A O B C
  -> InAngle_Point B O A C.
Proof.
  intros. red in H. red. tauto.
Qed.

Lemma OutAngle_Ipsilateral_S_unColH : forall H O K L, 
  OutAngle_Point H O K L -> 
  Ipsilateral_S O H K L -> ~ ColH K O L.
Proof.
  intros. 
  apply exc_Ipsilateral_S' in H1.
  apply exc_Ipsilateral_S in H1. 
  intro. pose proof (Ipsilateral_S_P H O L K H1 H2).
  destruct H0.
  - apply Heteromeral_S_notline in H0 as [].
    apply H4. ColH_P. 
  - pose proof (Heteromeral_S_ColH O H K L H0 H2).
    red in H3. apply BetH_1_3 in H4. tauto. 
Qed.


Lemma Point_Angle : forall A O B P, Cof A O B P 
  -> ~ ColH A O B -> P<>O -> 
  InAngle_Point A O B P \/ 
  OutAngle_Point A O B P \/ 
  Ipsilateral_P A P O \/ Ipsilateral_P B P O.
Proof.
  intros. destruct (classic (Ipsilateral_S O A B P)).
  - destruct (classic (Ipsilateral_S O B A P)).
    + left. red. tauto.
    + pose proof (Four_Point O B A P) as []. 
      Cof_P. n_ColH_P.
      * left. red. tauto.
      * destruct H4. apply exc_Ipsilateral_S' in H2.
        pose proof (Ipsilateral_S_P A O B P H2).
        lapply H5; auto. ColH_P. 
        right. left. red. tauto.
  - pose proof (Four_Point O A B P) as []; try tauto.
    Cof_P. n_ColH_P.
    destruct H3. destruct (classic (BetH A O P)).
    + right. left. left.
      eapply BetH_Heteromeral_S; eauto. n_ColH_P. 
    + destruct (classic(A = P)). 
      * subst. apply SamePoint_Ipsilateral_P in H1; auto.  
      * assert( BetH O P A \/ BetH A O P \/ BetH O A P).
        { apply Theorem4_1; auto. 
          apply not_ColH in H0. IST. }
        destruct H6 as [H6|[H6|H6]]; try tauto.
        apply BetH_Ipsilateral in H6. auto.
        apply BetH_Ipsilateral in H6.
        apply exc_Ipsilateral_P in H6; auto. 
     + right. left. red. tauto.
Qed.

Lemma OutAngle_Isp : forall A B C D, 
  OutAngle_Point A B C D -> 
  Ipsilateral_S A B C D -> Heteromeral_S B C A D.
Proof.
  intros. destruct H; auto.
  apply exc_Ipsilateral_S' in H0.
  apply not_Heteromeral_Ipsilateral_S in H. tauto.
Qed.

Lemma BetH_unColH : forall A B C D, 
  ~ ColH A B C -> BetH A B D -> ~ ColH D B C.
Proof.
  intros. pose proof H0. 
  apply BetH_diff_P in H1 as [H1'[]].
  apply BetH_1_1 in H0.
  pose proof (ColH_n_ColH A B C D H1 H2 H H0) as [].
  n_ColH_P. 
Qed.

Lemma Point_Angle' : forall A B C D P, 
  ~ ColH A B C -> BetH A B D -> ~ ColH P B C -> 
  Ipsilateral_S A B P C -> 
  InAngle_Point A B C P /\ OutAngle_Point D B C P \/ 
  InAngle_Point D B C P /\ OutAngle_Point A B C P.
Proof.
  intros. 
  pose proof (BetH_unColH A B C D H H0).
  pose proof (BetH_Heteromeral_S B C A D).
  pose proof (Ips_Cof A B P C H2) as H2A.
  pose proof (Point_Angle A B C P) as [].
  Cof_P. n_ColH_P. apply not_ColH in H1. tauto.
  - left. split; auto. red.
    destruct H5.
    apply exc_Ipsilateral_S in H6.
    left. apply exc_Heteromeral_S.
    eapply Ipsilateral_Heteromeral_S; eauto.
    apply exc_Heteromeral_S. 
    apply H4; auto. n_ColH_P.
  - destruct H5.
    * pose proof H0. 
      pose proof H6 as H6A.
      apply BetH_1_1 in H6. 
      right. split; auto. red. 
      apply exc_Ipsilateral_S' in H2.
      split. apply exc_Ipsilateral_S.
      eapply Ipsilateral_S_ColH; eauto.
      apply BetH_diff23 in H6A; auto. ColH_P.
      apply (Heteromeral_S_ComPoint B C D P A).
      apply H4; auto. n_ColH_P.
      apply (OutAngle_Isp A B C P); auto. 
      apply exc_Ipsilateral_S'. 
      apply exc_Ipsilateral_S. auto.
    * destruct H5. red in H5.
      apply Ipsilateral_S_notline in H2. 
      tauto. destruct H1. 
      destruct H5 as [H5[H6[]]]. ColH_P. 
Qed.

Lemma InAngle_Ipsilateral_P :forall A O B P Q, 
  InAngle_Point A O B P -> InAngle_Point A O B Q -> 
  ColH O P Q -> Ipsilateral_P P Q O.
Proof.
  intros. destruct H,H0. 
  apply exc_Ipsilateral_S in H0. 
  apply exc_Ipsilateral_S in H.
  pose proof (Ipsilateral_S_ComPoint O A P Q B H H0).
  apply different_Ipsilateral_S in H as []. 
  apply different_Ipsilateral_S in H0 as [].
  repeat(split; auto). ColH_P.
  intro. destruct H4. apply Incid_1 in H4 as [l[]].
  assert(Ipsilateral_L P Q l). { apply H8; tauto. }
  apply Ipsilateral_L_notcut in H10. 
  assert(cut l P Q). { repeat split; try tauto. 
  exists O; tauto. } tauto.
Qed.


(* 连接角内两点的线段完全在角内 *)
Corollary Seg_in_Angle : forall A O B C D P,
  InAngle_Point A O B C -> InAngle_Point A O B D -> 
  BetH C P D -> InAngle_Point A O B P.
Proof.
  intros. destruct H,H0.
  split. apply (BetH_Ipsilateral_S A O B C D); auto. 
  apply (BetH_Ipsilateral_S B O A C D); auto. 
Qed.



(* 若点H在h上，而且点K在k上，则线段HK完全在角内 *)
Corollary Seg_in_Angle' : forall A O B A' B' P, 
  ~ ColH A O B ->
  Ipsilateral_P A A' O -> Ipsilateral_P B B' O -> 
  BetH A' P B' -> InAngle_Point A O B P.
Proof.
  intros. pose proof H0 as H0'. 
  apply exc_Ipsilateral_P in H0.
  pose proof H1 as H1'.
  apply exc_Ipsilateral_P in H1. 
  eapply Ipsilateral_P_InAngle; eauto.
  pose proof H2.
  apply (unColH_Ipsilateral_P A O B A' B') in H; auto.
  apply BetH_Ipsilateral in H2.
  apply BetH_1_3 in H3.
  apply BetH_Ipsilateral in H3. 
  split; eapply Ipsilateral_P_S; eauto; n_ColH_P. 
Qed.
  


Corollary Ray_InAngle : forall A O B P Q,
  InAngle_Point A O B P -> Ipsilateral_P P Q O -> 
  InAngle_Point A O B Q.
Proof.
  intros. pose proof H.
  destruct H1. 
  apply exc_Ipsilateral_S in H1.
  apply exc_Ipsilateral_S' in H1.
  apply exc_Ipsilateral_S in H2.
  apply exc_Ipsilateral_S' in H2.
  split; apply exc_Ipsilateral_S'; 
  apply exc_Ipsilateral_S;
  eapply Ipsilateral_P_Ipsilateral_S'; eauto.
Qed.  

Corollary Ray_OutAngle : forall A O B P Q,
  OutAngle_Point A O B P -> Ipsilateral_P P Q O ->
  OutAngle_Point A O B Q.
Proof.
  intros. pose proof H.
  destruct H1.
  - left. apply exc_Heteromeral_S' in H1.
    apply exc_Heteromeral_S' .
    eapply Ipsilateral_P_Heteromeral_S; eauto.
    apply SamePoint_Ipsilateral_P. 
    apply different_Heteromeral_S in H1. IST.
  - right. apply exc_Heteromeral_S' in H1.
    apply exc_Heteromeral_S' .
    eapply Ipsilateral_P_Heteromeral_S; eauto.
    apply SamePoint_Ipsilateral_P. 
    apply different_Heteromeral_S in H1. IST.
Qed.

Definition Coff A B C D E:= exists f, Incid_P_F A f /\
  Incid_P_F B f /\ Incid_P_F C f /\ 
  Incid_P_F D f /\ Incid_P_F E f.

(* 一条从点O起始的射线或者完全在角内，或者完全在角外 *)

Corollary Ray_Angle : forall A O B P Q, 
  Coff A O B P Q -> ~ ColH A O B -> 
  ~ Ipsilateral_P A P O -> ~ Ipsilateral_P B P O -> 
  Ipsilateral_P P Q O -> 
  InAngle_Point A O B Q \/ OutAngle_Point A O B Q.
Proof. 
  intros. pose proof H3.
  destruct H4 as [H3A[H3B H3C]].
  assert(Cof A O B P) as H'. {
  destruct H. exists x; tauto. } 
  pose proof (Point_Angle A O B P H' H0 H3A) as [].
  - left. eapply Ray_InAngle; eauto.
  - destruct H4; try tauto.
    right. eapply Ray_OutAngle; eauto. 
Qed. 

(* 一条完全在角内的射线与线段HK有交点 *)
Lemma Point_Heteromeral_L : forall l A B C, Incid B l 
  -> ~ Incid A l -> ~Incid C l 
  -> BetH A B C -> Heteromeral_L A C l.
Proof.
  intros. repeat(split; auto).
  exists B. tauto. 
Qed.

Lemma Is_He_P : forall A B C, 
  A<>B -> A<>C -> ColH A B C -> 
  Ipsilateral_P B C A \/ Heteromeral_P B C A.
Proof.
  intros. destruct (classic(B=C)).
  - subst. left. 
    apply SamePoint_Ipsilateral_P; auto.
  - assert(BetH A C B \/ BetH B A C \/ BetH A B C).
    { apply Theorem4_1; auto. }
    destruct H3. 
    + apply BetH_Ipsilateral in H3. auto.
    + destruct H3; auto. 
      apply BetH_Ipsilateral in H3.
      apply exc_Ipsilateral_P in H3. auto.
Qed.

Corollary joint_Inangle_Ray : forall A O B A' B' P, 
  InAngle_Point A O B P -> Ipsilateral_P A A' O -> 
  Ipsilateral_P B B' O -> exists I,
  Ipsilateral_P P I O /\ BetH A' I B'.
Proof.
  intros. assert(InAngle_Point A' O B' P) as H'. {
  eapply Ipsilateral_P_InAngle; eauto. } 
  pose proof H' as [].
  assert(O<>P). { 
  apply different_Ipsilateral_S in H3; tauto. }
  pose proof H4 as H4'.
  apply Incid_1 in H4 as [l[H4 H4'']]. (* OP所在直线l *)
  assert(A'<>O). { destruct H2; auto. }
  apply BetH_2 in H5 as [M]. (* 给出点M *)
  assert(~ColH A' O B') as H2'.
  { apply Ipsilateral_S_notline in H2 as [].
    n_ColH_P. }
  assert(~ColH A' M B'). { pose proof H5.
  apply BetH_1_1 in H5.
  apply ColH_n_ColH with (B:=O); auto;
  apply BetH_diff_P in H6 as [?[]]; auto. }  
  pose proof H2. 
  apply Ipsilateral_S_notline in H2 as [].
  assert(~ Incid A' l). { intro.
  apply H8. exists l; tauto. } 
  assert(~ Incid M l). { pose proof H5.
  apply BetH_1_1 in H10 as []. intro.
  apply BetH_diff23 in H5. 
  apply (line_eq O M x l) in H5; try tauto.
  subst. tauto. }
  assert(cut l A' M). { 
  repeat(split; auto). exists O; tauto. }
  assert(~Incid B' l). {
  apply Ipsilateral_S_notline in H3 as [].
  intro. apply H12. exists l; tauto. }
  assert (cut l A' B' \/ cut l M B') as [].
  { apply BetH_4 with H6; auto. 
    pose proof proj2_sig (Cid (Incid_4_1 A' M B' H6 )) as [].
    set (proj1_sig (Cid (Incid_4_1 A' M B' H6))) as f.
    assert (Incid_P_F O f). { apply (ColH_F A' M O); try tauto.
    apply BetH_1_2 in H5; auto. apply BetH_1_1 in H5.
    ColH_P.  }
    assert (Incid_P_F P f). { apply Ips_Cof in H7 as [f1].
    apply Incid_4_1 in H2' as [f2[]].
    assert(f2=f1). { apply H17; tauto. }
    assert(f2=f). { apply H17; tauto. }
    subst. tauto. } eapply Incid_6; eauto; tauto. }
  - destruct H13 as [H14A[H14[I[]]]].
    exists I. split; auto.
    apply (InAngle_Ipsilateral_P A O B); auto.
    apply (Seg_in_Angle' A O B A' B'); auto.
    apply InAngle_unColH  in H; auto.
    exists l; tauto.
  - destruct H13 as [H13'[H13[N[]]]].
    destruct (classic (BetH N O P)). 
    + apply BetH_1_1 in H5 as [l0].
      assert(~ Incid N l0). { intro.
      apply BetH_diff12 in H16.
      apply (line_eq N O l0 l) in H16; try tauto.
      subst. tauto. }
      assert(~ Incid P l0).
      { intro. assert (l=l0). { apply H4''; tauto. }
        subst. tauto. }
      assert (Heteromeral_L N P l0). {
      eapply Point_Heteromeral_L; eauto. tauto. }
      assert(Ipsilateral_S A' M B' N). {
      eapply Ipsilateral_P_S; eauto. 
      apply BetH_Ipsilateral in H15. auto. } 
      apply exc_Ipsilateral_S' in H7.
      assert(Ipsilateral_L B' N l0). { destruct H20.
      apply H21; tauto. }
      assert(Ipsilateral_L B' P l0). { destruct H7.
      apply H22; tauto. }
      apply exc_Ipsilateral_L in H22.
      apply exc_Ipsilateral_L in H21. 
      pose proof (Theorem8_3 l0 N P B' H21 H22).
      apply Ipsilateral_L_notcut in H23. red in H20. tauto.
     + assert (Heteromeral_S O B' A' M). 
       { pose proof H2 as H2''.
         apply not_ColH in H2. repeat split. tauto.
         intro. apply H2'. exists l0. tauto.
         intro. pose proof H5. apply BetH_diff23 in H20. 
         apply BetH_1_1 in H5 as []. 
         apply (line_eq O M l0 x) in H20; try tauto. 
         subst. apply H2'. exists x. tauto.
         exists O. tauto. } 
       assert (Heteromeral_S O B' A' N). {
       eapply Ipsilateral_P_Heteromeral_S; eauto.
       apply SamePoint_Ipsilateral_P. apply not_ColH in H2; tauto. 
       apply BetH_Ipsilateral; apply BetH_1_3; auto. }
       assert(N<>O). { apply different_Heteromeral_S in H18. IST. }
       assert(P<>N). { intro. subst.
       red in H'. apply not_Heteromeral_Ipsilateral_S in H18; tauto. } 
       assert (Ipsilateral_P P N O \/ Heteromeral_P P N O) as [].
       { eapply Is_He_P; eauto. exists l; tauto. }
       pose proof (Ray_InAngle A' O B' P N H' H21).
       destruct H22 as [H22'[]]. 
       destruct H18. apply Incid_1 in H18 as [l0[]].
       assert(Ipsilateral_L A' N l0). { apply H23; tauto. } 
       assert(Heteromeral_L A' N l0). { apply H24; tauto. }
       apply Ipsilateral_L_notcut in H26. tauto. 
       red in H21. apply BetH_1_3 in H21. tauto.
Qed.
       

Corollary joint_Inangle_Ray' : forall A O B P, 
  InAngle_Point A O B P -> 
  exists I, Ipsilateral_P P I O /\ BetH A I B.
Proof.
  intros. pose proof H. destruct H. 
  apply different_Ipsilateral_S in H as [H H'].
  apply different_Ipsilateral_S in H1 as [H1 H1'].
  assert(A<>O /\ B<>O) as []. { auto. }
  apply SamePoint_Ipsilateral_P in H2. 
  apply SamePoint_Ipsilateral_P in H3.
  eapply joint_Inangle_Ray; eauto.
Qed.

Lemma Ips_He : forall A B C D, Ipsilateral_S A B C D -> 
  Ipsilateral_S A C B D -> Heteromeral_S A D B C.
Proof.
  intros. assert (InAngle_Point B A C D). { red. tauto. }
  pose proof (joint_Inangle_Ray' B A C D H1) as [I[]].
  apply Ipsilateral_S_notline in H as [].
  destruct (classic (D=I)).
  - subst. apply exc_Heteromeral_S'.
    eapply BetH_Heteromeral_S; eauto. n_ColH_P.
  - destruct H2 as [H2[H6[]]].
    assert(~ ColH A I B /\ ~ ColH D I B) as [].
    { apply ColH_n_ColH; auto. n_ColH_P. ColH_P. } 
    assert(Heteromeral_S I D B C). {
    apply BetH_Heteromeral_S; auto. n_ColH_P. }
    apply exc_Heteromeral_S' in H11.
    apply exc_Heteromeral_S'.
    eapply Heteromeral_S_ColH'; eauto. ColH_P.
Qed.
 

Lemma Ips_He_Ips : forall A B C D , 
  Ipsilateral_S A B C D ->                         
  Heteromeral_S A D B C -> Ipsilateral_S A C B D.
Proof.
  intros. destruct H0.
  apply Incid_1 in H0 as [l[]].
  assert(Heteromeral_L B C l). {
  apply H1; tauto. }
  destruct H3 as [H3'[H3''[I[]]]].
  pose proof H4 . apply BetH_1_3 in H4.
  pose proof H as H'. 
  apply Ipsilateral_S_notline in H' as [H' H''].
  apply BetH_Ipsilateral in H4.
  apply (Ipsilateral_P_S A) in H4.
  apply BetH_Ipsilateral in H5.
  apply (Ipsilateral_P_S A) in H5; auto.
  apply exc_Ipsilateral_S in H5.
  apply exc_Ipsilateral_S in H.
  pose proof (Ipsilateral_S_ComPoint A B D I C H H5).
  apply exc_Ipsilateral_S' in H6.
  apply Ipsilateral_S_P in H6.
  apply exc_Ipsilateral_S'. apply exc_Ipsilateral_S.
  apply Ipsilateral_P_Ipsilateral_S' with (C:=I).
  apply exc_Ipsilateral_S'. apply exc_Ipsilateral_S.
  auto. apply exc_Ipsilateral_P; auto.
  exists l; tauto. n_ColH_P.
Qed.



Lemma In_Outangle : forall H O K L, InAngle_Point H O K L 
 -> OutAngle_Point H O L K.
Proof.
  intros. left. red in H0. apply Ips_He; tauto.
Qed.


Lemma Out_InAngle : forall H O K L, 
  OutAngle_Point H O K L -> 
  Ipsilateral_S O H K L -> InAngle_Point H O L K.
Proof.
  intros. split. apply exc_Ipsilateral_S. auto. 
  destruct H0.
  - apply Ips_He_Ips; auto. 
    apply exc_Ipsilateral_S; auto. 
  - apply not_Heteromeral_Ipsilateral_S in H0. tauto.
Qed.
  
       
Lemma thAngle_In_Out : forall O H K L, ~ ColH H O K ->
  Ipsilateral_S O L H K ->
  (InAngle_Point L O H K /\ OutAngle_Point L O K H) \/ 
  (InAngle_Point L O K H /\ OutAngle_Point L O H K).
Proof.
  intros. pose proof H1 as H1'.
  apply Ipsilateral_S_notline in H1' as [].
  pose proof (Ips_Cof O L H K H1) as HF. 
  pose proof (Point_Angle L O H K) as [].
  Cof_P. n_ColH_P. apply not_ColH in H3. IST.
  - left. split; auto. 
    apply In_Outangle; auto. 
  - destruct H4.
    + right. split; auto. apply Out_InAngle; auto. 
    + destruct H4; destruct H4 as [H4[?[]]]. destruct H3.
      ColH_P. tauto. 
Qed.


Lemma InAngle_double : forall H K L M O, 
  InAngle_Point M O K L -> 
  InAngle_Point M O H K -> InAngle_Point M O H L.
Proof.
  intros. pose proof H1. apply InAngle_diff in H1 as [].
  assert(K<>O). { apply InAngle_diff in H0. tauto. }
  apply SamePoint_Ipsilateral_P in H1.
  apply SamePoint_Ipsilateral_P in H3.
  pose proof (joint_Inangle_Ray M O H M H K H2 H1 H3).
  destruct H5 as [K'[]].
  pose proof (joint_Inangle_Ray M O K M K' L H0 H1 H5).
  destruct H7 as [L'[]].
  pose proof (lem2_T5 M L' K' H H8 H6) as [].
  apply InAngle_unColH in H2.
  pose proof (Seg_in_Angle' M O H M H L' H2 H1 H3 H10).
  apply exc_Ipsilateral_P in H7. 
  eapply Ray_InAngle; eauto.
Qed.
  
