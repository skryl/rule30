import Rule30.WatchHeadChipProgram

/-! Safety of every unread interval on the tape. The scan includes
windows straddling boundaries of unequal-width cards. -/
namespace Rule30.HeadChip
open Packet Plan.Packed Ruler
open HeadLift (Rail Quiet)

/-- Seven extra bits from the card immediately above this one. -/
def cap (p : Nat) := Card.pace.field (p+8)

def scan (z : Nat) : Nat → Nat
  | 0 => ones 243
  | n+1 =>
    let v := z >>> n
    scan z n &&& (if (173:Nat).testBit n then v else v ^^^ ones 243)

theorem matchAt (z n i : Nat) (l : i<243)
    (h : ∀ k<n,z.testBit (i+k)=(173:Nat).testBit k) :
    (scan z n).testBit i=true := by
  induction n with
  | zero => simp [scan,l]
  | succ n ih =>
    have e := h n (by omega)
    rw [scan,Nat.testBit_and,ih (fun k a => h k (by omega)),Bool.true_and]
    cases f : (173:Nat).testBit n <;> simp [f,Nat.testBit_xor,Nat.testBit_shiftRight,
      Nat.add_comm n i,e,l]

set_option maxHeartbeats 2000000 in
theorem guards (i : Fin 9) (p : Fin 15) :
    let c := catalog i
    agree 7 (c.field p.val) (cap (p.val+c.shift))=true ∧
      (scan (join 1 c.width (c.field p.val) (cap p.val)) 8 &&& ones c.width)=0 := by
  decide +revert +kernel

theorem guard (c : Card) (p : Nat) :
    agree 7 (c.field p) (cap (p+c.shift))=true ∧
    (scan (join 1 c.width (c.field p) (cap p)) 8 &&& ones c.width)=0 := by
  apply listed (fun a => agree 7 (a.field p) (cap (p+a.shift))=true ∧
    (scan (join 1 a.width (a.field p) (cap p)) 8 &&& ones a.width)=0) _ c
  intro i
  have e := guards i ⟨p%15,by omega⟩
  dsimp only [cap] at e
  rw [Card.samePhase _ (p:=p%15) (r:=p) (by omega),
    Card.samePhase _ (p:=p%15+(catalog i).shift+8) (r:=p+(catalog i).shift+8) (by omega),
    Card.samePhase _ (p:=p%15+8) (r:=p+8) (by omega)] at e
  exact e

variable {x : Row} {j z : Int} {p : Nat} {s : Tape}

theorem clear (c : Card) (p : Nat) (i : Nat) (l : i<c.width)
    (h : ∀ k<8,(join 1 c.width (c.field p) (cap p)).testBit (i+k)=x (z+↑k)) :
    ¬Has x z 8 173 := by
  intro a
  have m := matchAt (join 1 c.width (c.field p) (cap p)) 8 i (by have := c.widths;omega)
    (fun k u => by rw [h k u,a k u])
  have b := congrArg (fun v : Nat => v.testBit i) (guard c p).2
  simp [Nat.testBit_and,m,l] at b

theorem Deck.seam {j : Int} {p : Nat} {s : Tape} (d : Deck x j p s)
    (a : Has x j 7 (cap p)) (l : z<j) : ¬Has x z 8 173 := by
  by_cases f : j-↑(s 0).width≤z
  · have w := d.top.append (m:=7) (b:=cap p) (by rw [Int.sub_add_cancel];exact a)
    apply clear (s 0) p (z-(j-↑(s 0).width)).toNat (by omega)
    intro k g
    rw [w _ (by omega)]
    congr 1
    omega
  have b : Has x (j-↑(s 0).width) 7 (cap (p+(s 0).shift)) :=
    d.top.replace (by have := (s 0).widths;omega) (guard _ _).1
  exact d.tail.seam b (by omega)
termination_by (j-z).toNat
decreasing_by have := (s 0).widths;omega

theorem Deck.dark (d : Deck x j p s) (l : z+8≤j) : ¬Has x z 8 173 := by
  by_cases f : j-↑(s 0).width≤z
  · let i := (z-(j-↑(s 0).width)).toNat
    apply clear (s 0) p i (by unfold i;omega)
    intro k g
    have u : i+k<(s 0).width := by unfold i;omega
    have e := join_left (L:=1) (x:=(s 0).field p) (y:=cap p) (j:=0) (by decide) u
    simp only [Plan.Packed.bit,Nat.one_mul,Nat.add_zero] at e
    rw [e,d.top _ u]
    congr 1
    unfold i
    omega
  have b : Has x (j-↑(s 0).width) 7 (cap (p+(s 0).shift)) :=
    d.top.replace (by have := (s 0).widths;omega) (guard _ _).1
  exact d.tail.seam b (by omega)

end Rule30.HeadChip
