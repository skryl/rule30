import Rule30.TappedWide

namespace Rule30.Ruler.Tapped.Six.Route
open Wide

private theorem edge {x y : Row} {a b i : Nat} (p : Band x a) (q : Band y b) (lo : i<60)
    (bit : a.testBit i ≠ b.testBit i)
    (eq : ∀ j : Fin 60, i<j.val → a.testBit j.val=b.testBit j.val) :
    Rightmost x y (-40+i) := by
  constructor
  · rwa [p.body _ lo,q.body _ lo] at bit
  intro j hj
  by_cases hi : 20≤j
  · exact (p.tail j hi).trans (q.tail j hi).symm
  let k : Fin 60 := ⟨(j+40).toNat,by omega⟩
  have e := eq k (by dsimp only [k];omega)
  rw [p.body _ k.isLt,q.body _ k.isLt,show -40+↑k.val=j by dsimp only [k];omega] at e
  exact e

theorem tap10 : ruler.fromSite 10 = -22 := by
  have h := edge (i:=18) (actual 32 (by decide)) (actual 0 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)
  rw [Nat.mul_zero,origin] at h
  exact (ruler.edge 10).unique h

theorem tap11 : ruler.toSite 10 = -23 := by
  have h := edge (i:=17) (actual 64 (by decide)) (actual 0 (by decide))
    (by decide) (by decide +kernel) (by decide +kernel)
  rw [Nat.mul_zero,origin] at h
  exact (ruler.edge 11).unique h

private def card : Nat → Nat
  | 0 => 30
  | 1 => 31
  | 2 => 62
  | _ => 63
private def late : Nat → Nat
  | 0 => 0xfbd06bffc1bf6f8
  | 1 => 0xfbd06bf91f2847b
  | 2 => 0xfbd06bffc1e45d9
  | _ => 0xfbd06bf91f6c5e5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem near : scan64 (strips (fun i => reference (card i))) 653 =
    strips late := by decide +kernel

def time (k : Nat) (b : Bool) := writeTime k b + 24576 + 26
def reader (k : Nat) (b : Bool) := frame (frame (issued k b) 24576) 26

theorem stamp (k : Nat) (b : Bool) : reader k b=frame seed (time k b) := by
  rw [reader,issued,← add,← add,time,Nat.add_assoc]

private theorem stage (j : Nat) (hj : j<4) :
    Band (frame seed (12288*card j+12*653)) (late j) := by
  have le : card j≤64 := by
    have h : ∀ k : Fin 4, card k.val≤64 := by decide
    exact h ⟨j,hj⟩
  have l : j<64 := by omega
  have p := (at_lane l (fun i => reference (card i))).mpr (actual (card j) le)
  have q := accept.many l p 653
  rw [near,at_lane l] at q
  rw [add];exact q

private theorem touched (j : Nat) (hj : j<4) :
    let b := decide (j%2=0)
    let k := j/2
    reader k b (-21)=true ∧ reader k b (-22)=decide (k=1) ∧
    frame (reader k b) 2 (-23)=(b || decide (k=1)) := by
  have check : ∀ i : Fin 4, time (i.val/2) (decide (i.val%2=0))=
      12288*card i.val+12*653+2 := by decide +kernel
  have chk := check ⟨j,hj⟩
  dsimp only at chk ⊢
  have pairs : ∀ i : Fin 4,
      (Packet.evolve (late i.val) 2).testBit 19=true ∧
      (Packet.evolve (late i.val) 2).testBit 18=decide (i.val/2=1) ∧
      (Packet.evolve (late i.val) 4).testBit 17=
        (decide (i.val%2=0) || decide (i.val/2=1)) := by decide +kernel
  obtain ⟨u,v,w⟩ := pairs ⟨j,hj⟩
  dsimp only at u v w
  have h := stage j hj
  have r := h.body.after (m:=20) 2 (by decide)
  rw [r 19 (by decide)] at u
  rw [r 18 (by decide)] at v
  rw [(h.body.after (m:=20) 4 (by decide)) 17 (by decide)] at w
  rw [stamp,chk,add,← add (frame seed (12288*card j+12*653))]
  exact ⟨u,v,w⟩

private theorem before_read (b : Bool) :
    reader 0 b (-21)=true ∧ reader 0 b (-22)=false := by
  cases b
  · exact ⟨(touched 1 (by decide)).1,(touched 1 (by decide)).2.1⟩
  exact ⟨(touched 0 (by decide)).1,(touched 0 (by decide)).2.1⟩

theorem next_tap (b : Bool) :
    frame (reader 0 b) 2 (-23)=b ∧ frame (reader 1 b) 2 (-23)=true := by
  cases b
  · exact ⟨(touched 1 (by decide)).2.2,(touched 3 (by decide)).2.2⟩
  exact ⟨(touched 0 (by decide)).2.2,(touched 2 (by decide)).2.2⟩

theorem settled (k : Nat) (b : Bool) :
    reader k b (-21)=true ∧ reader k b (-22)=decide (k%2=1) := by
  obtain ⟨u,v⟩ := before_read b
  rw [stamp] at u v
  have t : time k b=ruler.spacing 10*k+time 0 b := by
    unfold time writeTime before first
    rw [spacing]
    omega
  have z := ruler.intact 10 k (time 0 b) (-21) (by
    change ruler.fromSite 10< -21;rw [tap10];decide)
  have a := ruler.parity 10 k (time 0 b)
  change frame seed _ (ruler.fromSite 10)=(frame seed _ (ruler.fromSite 10) ^^ _) at a
  rw [tap10,v,Bool.false_xor] at a
  rw [stamp,t]
  exact ⟨z.trans u,a⟩

theorem advance (k : Nat) (b : Bool) :
    let w := reader k b
    let u := Channel.flipAt w (-20)
    w (-20)=b ∧ w (-21)=true ∧ w (-22)=decide (k%2=1) ∧
    frame w 1 (-21)=(!b) ∧ frame w 2 (-22)=(decide (k%2=1) ^^ b) ∧
    frame u 1 (-21)≠frame w 1 (-21) ∧ frame u 2 (-22)≠frame w 2 (-22) := by
  obtain ⟨a,m,r⟩ := (launched k b).guard
  obtain ⟨p,q⟩ := settled k b
  obtain ⟨c,d⟩ := two (x:=reader k b) a m
  obtain ⟨f,g⟩ := two_changed a m
  change reader k b (-20)=b at r
  change frame (reader k b) 1 (-21)=_ at c
  change frame (reader k b) 2 (-22)=_ at d
  refine ⟨r,p,q,?_,?_,f.symm,g.symm⟩
  · exact c.trans (by rw [p,r];cases b <;> rfl)
  exact d.trans (by rw [p,q,r];cases b <;> simp)

end Rule30.Ruler.Tapped.Six.Route
