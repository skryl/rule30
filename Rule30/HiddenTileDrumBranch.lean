import Rule30.HiddenTileDrumCross

/-! Three launches and one backward rule. The backward check
tries every possible pair of old eastern bits. -/
namespace Rule30.HiddenTile.Drum.Absorb
open Center (word_bit)
open Center.Reverse (short tail invert invert_ok)
open Center.Reverse renaming word → segment
open Rotor.Front.Pair.Compass.Queue.Flare.Coast (trimmed)

variable {x : Row} {j t p w g d z lo hi : Nat}

theorem one (h : segment x j 1=1) : x j=true := by
  have u := word_bit x j (n:=1) (k:=0) (by decide)
  rw [h,Int.natCast_zero,Int.add_zero] at u
  exact u.symm

theorem first : Good 0 1 g d 1 90 90 := by
  intro x j t _ a e h quiet
  have c : Before (run x t) (field (7*(t/7))) j := by
    rw [show 7*(t/7)=t by omega];exact a.west
  refine ⟨t+7*j,?_,by omega,by omega,by omega⟩
  apply First.after _ quiet
  exact (arm c (by omega) (one h)).first

theorem second : Good 87 1 g d 1 94 94 := by
  intro x j t _ a e h quiet
  have c : Before (run x t) (field (7*(t/7)+3)) j := by
    rw [show 7*(t/7)+3=t by omega];exact a.west
  refine ⟨t+(7*(j+1)-3),?_,by omega,by omega,by omega⟩
  apply First.after _ quiet
  exact ((highThree c (by omega) (one h)).delayed (by decide) (by omega))

theorem third : Good 63 5 g d 6 98 98 := by
  intro x j t _ a e h quiet
  have b : ∀ i : Nat, i<5 → run x t (↑j+↑i)=(6:Nat).testBit i := by
    intro i hi
    rw [←h,word_bit _ _ hi]
  have u := Echo.launch a.west e b
  refine ⟨t+(7*(j+1)+1),?_,by omega,by omega,by omega⟩
  apply First.after _ quiet
  exact Echo.State.report (by rw [show (↑(j+1):Int)-1=↑j by omega];exact u)

def legal (q y : Nat) := (y.testBit 0==field q (-1)) &&
  (field q (-1) || y.testBit 1==field q 0)

theorem backward (l : 0<d)
    (f : ∀ b : Fin 4, let y := invert z b.val w
      legal ((p+90)%91) y=true → Good ((p+90)%91) (w+1) g (d-1) (y/2) 127 0) :
    Good p w g d z lo hi := by
  intro x j t a h e u quiet
  have m := h.1
  cases t with
  | zero => omega
  | succ t =>
    have r := h.2 t (by omega) (by omega)
    let b : Fin 4 := ⟨segment (run x t) (↑j-1+↑w) 2,short ..⟩
    have v : invert z b.val w=segment (run x t) (↑j-1) (w+2) := by
      rw [←u,run,←invert_ok,Int.sub_add_cancel]
    have k := f b
    dsimp only at k
    rw [v,show w+2=w+1+1 by omega,tail,Int.sub_add_cancel] at k
    have prev : Past x j (d-1) t :=
      ⟨by omega,fun i hi li => ⟨(h.2 i (by omega) (by omega)).1,
        fun _ => (h.2 i (by omega) (by omega)).2 (by omega)⟩⟩
    suffices q : legal ((p+90)%91) (segment (run x t) (↑j-1) (w+1+1))=true by
      obtain ⟨i,_,_,r₁,r₂⟩ := k q x j t a prev (by omega) rfl (fun i li => quiet i (by omega))
      omega
    have c : field ((p+90)%91) (-1)=field t (↑j-1) := congruent (by omega)
    have s : field ((p+90)%91) 0=field t j := congruent (by omega)
    rw [legal,c,s,word_bit _ _ (by omega),word_bit _ _ (by omega),
      Int.natCast_zero,Int.natCast_one,Int.add_zero,Int.sub_add_cancel,
      r.1 _ (by omega),beq_self_eq_true,Bool.true_and]
    cases q : field t (↑j-1) with
    | true => rfl
    | false =>
      have z : run x t j=field t j := (r.2 (by omega)).2.1 (Int.le_refl _) q
      rw [z,beq_self_eq_true];rfl

structure Node where
  phase : Nat
  width : Nat
  guard : Nat
  wait : Nat
  bits : Nat
  low : Nat
  high : Nat

def Node.valid (a : Node) := Good a.phase a.width a.guard a.wait a.bits a.low a.high

def Node.covers (a : Node) (p w g d z lo hi : Nat) :=
  a.phase==p && decide (a.width≤w) && decide (a.guard≤g) &&
    decide (a.wait≤d) && z%2^a.width==a.bits && decide (lo≤a.low ∧ a.high≤hi)

theorem Node.apply {a : Node} (h : a.valid) (b : a.covers p w g d z lo hi=true) :
    Good p w g d z lo hi := by
  simp only [covers,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at b
  intro x j t l a e u quiet
  obtain ⟨i,c,q,h₁,h₂⟩ := h x j t (by omega) (forget a (by omega)) (by omega)
    (by rw [←trimmed _ _ b.1.1.1.1.2,u,b.1.2]) quiet
  exact ⟨i,c,q,by omega,by omega⟩

end Rule30.HiddenTile.Drum.Absorb
