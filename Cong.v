Require Export Order.

(* Group 3:合同公理 *)

(* 线段的合同 *)
Parameter CongH : Point -> Point -> Point -> Point -> Prop.

Axiom CongH_1 : forall A B A' P, A <> B -> A' <> P -> 
  exists B', Ipsilateral_P  B' P A' /\ CongH A B A' B'.

Axiom CongH_1_1 : forall A B C D, CongH A B C D 
  -> CongH A B D C /\ CongH B A C D /\ CongH B A D C.

Axiom CongH_2 : forall A B C D E F,
  CongH A B E F -> CongH C D E F -> CongH A B C D.



 (* 每一条线段都和它自己合同 *)
Corollary CongH_self : forall A B, A <> B -> CongH A B A B.
Proof.
  intros. pose proof (CongH_1 A B A B H H).
  destruct H0,H0,H0.
  eapply CongH_2; eauto; 
  apply CongH_1_1 in H1; tauto. 
Qed.  

(* 线段合同的对称性 *)
Corollary CongH_symmetry : forall A B C D, A<>B -> C<>D -> 
  CongH A B C D -> CongH C D A B.
Proof.
  intros. pose proof (CongH_self C D H0). 
  eapply CongH_2; eauto.
Qed.

(* 线段合同的传递性 *)
Corollary CongH_transitivity : forall A B C D E F, A<>B ->
  C<>D -> E<>F -> CongH A B C D -> 
  CongH C D E F -> CongH A B E F.
Proof.
  intros. pose proof (CongH_symmetry C D E F H0 H1 H3).
  apply (CongH_2 A B E F C D); auto. 
Qed. 

Corollary CongH_2_exc : forall A B C D E F, 
  A<>B -> C<>D -> E<>F ->
  CongH A B C D -> CongH A B E F -> CongH C D E F.
Proof.
  intros. apply CongH_symmetry in H2; auto.
  apply CongH_symmetry in H3; auto.
  apply CongH_2 with (E := A) (F := B); auto.
Qed.


Axiom CongH_3 : forall A B C A' B' C', BetH A B C
  -> BetH A' B' C' -> CongH A B A' B' -> CongH B C B' C'
  -> CongH A C A' C'.

