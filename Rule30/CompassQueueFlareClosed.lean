import Rule30.CompassQueueFlareRounds

/-! Entering the stationary shield during a wait is a certificate
of permanent silence. The certificate constrains only a prefix. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rounds
open Fast (Top)
open Center (word_bit)
open Center.Reverse (word short)

variable {x : Row} {n y : Nat}

set_option maxHeartbeats 2000000 in
private theorem safe : ∀ t : Fin 11,
    Fixed 9 (18+39*↑t.val) (shield t.val) (shield ((t.val+1)%11)) := by
  decide +kernel

def Protected (x : Row) (n : Nat) (t : Nat) :=
  Band x (gate n) (18+39*↑(t%11)) 9 (shield (t%11))

theorem persist {j : Nat} (b : Protected x n j) (t : Nat) :
    Protected (run x t) n (j+t) := by
  induction t with
  | zero => exact b
  | succ t ih =>
    have z := Band.next ih (fixed (by decide) (safe ⟨(j+t)%11,by omega⟩))
    dsimp only at z
    rw [show back false=0 from rfl,Int.sub_zero,Int.sub_zero,
      show ((j+t)%11+1)%11=(j+(t+1))%11 by omega] at z
    exact z.phase (by omega)

def shut (y : Nat) :=
  (walk y 9%1024==0x25a) && (shield 10).testBit ((walk y 9>>>10)%512)

theorem closes (b : Armed x (site n)) (h : Top x (site n) y) (g : shut y=true) :
    Protected (run x 9) (n+1) 10 := by
  rw [shut,Bool.and_eq_true,beq_iff_eq] at g
  have q := path b h (by decide : 9≤11)
  have c := (b.prefix 9 (by decide)).1
  have d : gate (n+1)=site n+↑(10:Nat) := by unfold gate site;omega
  constructor
  · intro i hi
    by_cases e : i<site n
    · rw [c _ e]
      exact same (by omega)
    obtain ⟨k,rfl⟩ : ∃ k : Nat,i=site n+↑k := ⟨(i-site n).toNat,by omega⟩
    have hk : k<10 := by omega
    have w (i : Fin 10) : (0x25a:Nat).testBit i.val=bit (18+39*10+↑i.val-10) := by
      revert i;decide +kernel
    have v := congrArg (fun a : Nat => a.testBit k) g.1
    change (walk y 9%2^10).testBit k=(0x25a:Nat).testBit k at v
    rw [Nat.testBit_mod_two_pow,decide_eq_true hk,Bool.true_and] at v
    have r := w ⟨k,hk⟩
    dsimp only at r
    rw [q k,v,r]
    congr 1
    omega
  rw [d,packed (q.higher 10)]
  exact g.2

theorem silent (b : Armed x (site n)) (h : Top x (site n) y) (g : shut y=true) :
    ¬rings x := by
  rintro ⟨t,u⟩
  by_cases e : t<9
  · exact (b.prefix t (by omega)).1.quiet (by unfold site;omega) (by unfold site;omega) u
  rw [show t=9+(t-9) by omega,run_add] at u
  have p := persist (closes b h g) (t-9)
  exact p.1.quiet (by unfold gate;omega) (by unfold gate;omega) u

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rounds
