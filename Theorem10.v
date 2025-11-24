Require Export Order.

Definition Ipsilateral_f A A' f := 
  ~ Incid_P_F A f /\ ~ Incid_P_F A' f /\ 
  ~ (exists P, BetH A P A' /\ Incid_P_F P f).

Definition Heteromeral_f A B f :=  
  ~ Incid_P_F A f /\ ~ Incid_P_F B f /\ 
  (exists P, BetH A P B /\ Incid_P_F P f).

Theorem Theorem10_1 : forall A A' P f, Ipsilateral_f A P f 
  ->  Ipsilateral_f A' P f ->  Ipsilateral_f A A' f.
Proof.
  intros. destruct H as [H[]].
  destruct H0 as [H0[]].
  repeat split; auto.
  intro. destruct H5 as [C[]].
  pose proof H5. apply BetH_1_2 in H5.
  pose proof H7. apply BetH_1_1 in H7 as [].
  destruct (classic ( ColH A A' P)).
  - destruct H9 as [l]. pose proof H5.
    apply (line_eq A A' x l) in H5; try tauto.
    subst. assert(~Incid_L_F l f).
    { intro. apply H. apply H5. tauto. }
    apply Theorem1_3 in H5 as [].
    + destruct H5 as [O[]].
      assert(P<>O /\ A<>O /\ A'<>O).
      { repeat split; IST. } 
      assert(Ipsilateral_P A P O).
      { repeat split; try tauto. exists l; tauto.
        intro. apply H2. exists O; tauto. } 
      assert(Ipsilateral_P A' P O).
      { repeat split; try tauto. exists l; tauto.
        intro. apply H4. exists O; tauto. }
      pose proof (Common_Ipsilateral_P A A' P O H13 H14).
      destruct H15 as [H15[?[]]].
      assert(O=C). { apply H11. tauto. } 
      subst. tauto.  
    + apply H5. exists C. tauto. 
  - apply Incid_4_1 in H9 as [f1[]].
    assert(f<>f1). { IST. }
    apply Theorem1_2 in H11 as [].
    + apply H11. exists C. split; auto.
      apply (ColH_F A A'); try tauto.
      exists x; tauto.
    + destruct H11 as [l[[H11]]].
      assert(Ipsilateral_L' A P l f1).
      { repeat split; try tauto; auto. intro.
        destruct H14 as [H14[?[I[]]]].
        apply H2. exists I; auto. }
      assert(Ipsilateral_L' A' P l f1).
      { repeat split; try tauto; auto. intro.
        destruct H15 as [H15[?[I[]]]].
        apply H4. exists I; auto. }
      apply Ip_L in H14. apply Ip_L in H15.
      apply (Theorem8_3 l A A' P ) in H14; auto.
      apply Ip_L' in H14. 
      destruct (classic (Incid C l)).
      assert(cut l A A'). { repeat split; try tauto.
      exists C. tauto. } tauto.
      assert(Incid_P_F C f1). { 
      apply (ColH_F A A'); try tauto.
      exists x; tauto. }
      pose proof (Theorem2_1 l C H16) as [f2[]].
      assert(f2=f1). { apply H19; tauto. }
      assert(f2=f). { apply H19; tauto. }
      subst. tauto.
Qed.



Theorem Theorem10_2 : forall A A' P f, Heteromeral_f A P f 
  -> Heteromeral_f A' P f -> Ipsilateral_f A A' f.
Proof.
  intros. destruct H as [H[?[B[]]]].
  destruct H0 as [H0[?[C[]]]].
  repeat split; auto.
  intro. destruct H7 as [O[]].
  pose proof H7. apply BetH_1_2 in H7.
  pose proof H9. apply BetH_1_1 in H10 as [].
  assert(A<>P/\A'<>P) as []. {
  apply BetH_1_2 in H2. apply BetH_1_2 in H5. auto. }
  pose proof H2. pose proof H5. 
  apply BetH_1_1 in H13. apply BetH_1_1 in H14.
  destruct (classic ( ColH A A' P)).
  - destruct H15 as [l].
    assert(~Incid_L_F l f). { intro.
    apply H. apply H16. tauto. }
    apply (line_eq A A' x l) in H7; try tauto. subst.
    apply Theorem1_3 in H16 as [].
    + destruct H7 as [D[]].
      assert(D=O). { apply H16. tauto. } subst. 
      assert(O=B). { apply H16.
      split; auto. destruct H13 as [].
      apply (line_eq A P x l) in H11; try tauto.
      subst; tauto. } subst.
      assert(B=C). { apply H16.
      split; auto. destruct H14 as [].
      apply (line_eq A' P x l) in H12; try tauto.
      subst; tauto. } subst.
      pose proof ( BetH_Ips_P A A' C P H2 H5). tauto.
    + apply H7. exists O. tauto.
  - apply Incid_4_1 in H15 as [f1[]].
    assert(f<>f1). { IST. }
    apply Theorem1_2 in H17 as [].
    + apply H17. exists O.
      split; auto. 
      apply (ColH_F A A'); try tauto.
      exists x; tauto.
    + destruct H17 as [l[[H17]]].
      assert(Incid B l). {
      destruct (classic (Incid B l)); auto.
      pose proof (Theorem2_1 l B H20) as [f2[]].
      assert(f2=f). { apply H22. tauto. } subst.
      assert(f=f1). { apply H22. split; auto.
      apply (ColH_F A P); try tauto.
      destruct H13. exists x0; tauto. } subst. tauto. }
      assert(Incid C l). {
      destruct (classic (Incid C l)); auto.
      pose proof (Theorem2_1 l C H21) as [f2[]].
      assert(f2=f). { apply H23. tauto. } subst.
      assert(f=f1). { apply H23. split; auto.
      apply (ColH_F A' P); try tauto.
      destruct H14. exists x0; tauto. } subst. tauto. }
      assert(Ipsilateral_L A A' l).
      { exists P. repeat split; auto. exists B; auto.
        exists C; auto. } apply Ip_L' in H22.
      assert(cut l A A'). { repeat split; auto.
      exists O. split; auto.
      destruct (classic (Incid O l)); auto.
      pose proof (Theorem2_1 l O H23) as [f2[]].
      assert(f2=f). { apply H25. tauto. } subst.
      assert(f=f1). { apply H25. split; auto.
      apply (ColH_F A A'); try tauto. exists x; tauto. }
      subst. tauto. } tauto.
Qed.




Theorem Theorem10_3 : forall A A' P f, Ipsilateral_f A P f 
  -> Heteromeral_f A' P f -> Heteromeral_f A A' f.
Proof.
  intros. destruct H as [H[]]. clear H1.
  destruct H0 as [H0[?[B[]]]].
  repeat split; auto.
  pose proof H3. pose proof H5. 
  apply BetH_1_1 in H5. apply BetH_1_2 in H6.
  destruct (classic ( ColH A A' P)).
  - destruct H7 as [l].
    assert(~Incid_L_F l f). { intro.
    apply H. apply H8. tauto. }
    destruct H5 as [].
    apply (line_eq A' P x l) in H6; try tauto.
    subst.
    apply Theorem1_3 in H8 as [].
    + destruct H6 as [O[]]. 
      assert(Ipsilateral_P A P O).
      { repeat split; try IST. exists l; tauto.
        intro. apply H2. exists O. tauto. }
      assert(O=B). { apply H8. tauto. } subst.
      apply (Ipsilateral_Heteromeral_P A A' P B) in H9; auto.
      exists B. auto.
    + destruct H6. exists B. tauto. 
  - apply Incid_4_1 in H7 as [f1[]].
    assert(f<>f1). { IST. }
    apply Theorem1_2 in H9 as [].
    + destruct H9. exists B. split; auto.
      apply (ColH_F A' P); try tauto.
      destruct H5. exists x; tauto.
    + destruct H9 as [l[[H9]]].
      assert(Ipsilateral_L' A P l f1).
      { repeat split; auto; try tauto. intro. 
        destruct H12 as [H12[?[I[]]]].
        apply H2. exists I; auto. }
      apply Ip_L in H12.
      assert(Heteromeral_L A' P l). {
      repeat split; auto. exists B. split; auto.
      destruct (classic (Incid B l)); auto.
      pose proof (Theorem2_1 l B H13) as [f2[]].
      assert(f2=f). { apply H15. tauto. } subst.
      assert(f=f1). { apply H15. split; auto.
      apply (ColH_F A' P); try tauto. 
      destruct H5. exists x; tauto. }
      subst. tauto. } pose proof (Theorem8_1 l P A A' H12 H13).
      destruct H14 as [H14[]].
      destruct H16 as [I[]]. exists I. auto.
Qed.


