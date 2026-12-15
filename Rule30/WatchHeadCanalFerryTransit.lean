import Rule30.WatchHeadCanalFerryStep

/-! Exact transmission through any number of relays. The
unmodified Rule 30 history is one allowed history. The stronger
quantifier excludes dependence on any four-tick echo, at any
combination of the relays. -/
namespace Rule30.Cable.Ferry
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Center.Reverse (word)
open Dual.Guard (reading splitWord)

inductive Transit : Row → Int → Nat → Row → Prop where
  | stop {x z : Row} {m : Int} (same : Below z x (m+1)) : Transit x m 0 z
  | go {x u v z : Row} {m : Int} {k : Nat}
      (same : Below u x (m+1)) (later : Fresh u v m)
      (next : Transit (run v 7) (m-3) k z) : Transit x m (k+1) z

variable {m : Int} {k : Nat} {x y z : Row}

theorem natural (x : Row) (m : Int) (k : Nat) : Transit x m k (run x (11*k)) := by
  induction k generalizing x m with
  | zero => exact .stop (fun _ _ => rfl)
  | succ k ih =>
    rw [show 11*(k+1)=4+7+11*k by omega,run_add,run_add]
    exact .go (u:=x) (v:=run x 4) (fun _ _ => rfl) (fun _ _ => rfl) (ih ..)

theorem Transit.arrives (u : Transit x m k z) (h : Ready y m k) (a : Below x y m) :
    let j := m-3*↑k
    Ready z j 0 ∧ Below z (run y (11*k)) j ∧ z j=x m := by
  induction u generalizing y with
  | @stop x z m e =>
    simp only [Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero,run]
    have p : Below z y m := fun i l => (e i (by omega)).trans (a i l)
    exact ⟨h.lower p,p,e m (by omega)⟩
  | @go x u v z m k e f q ih =>
    obtain ⟨b,c⟩ := h.protected (x:=u) (fun i l => (e i (by omega)).trans (a i l)) f
    have r := ih h.step b
    dsimp only at r ⊢
    rw [show m-3*↑(k+1:Nat)=m-3-3*↑k by omega,show 11*(k+1)=11+11*k by omega,run_add]
    exact ⟨r.1,r.2.1,r.2.2.trans (c.trans (e m (by omega)))⟩

theorem Ready.leave (h : Ready x m 0) : run x 4 (m-4)=x m := by
  have s : word x (m-8) 8=19 := by
    rw [matchWord (y:=wall) (b:=-8) (fun j u v => by
      rw [h _ (by omega) (by omega),medium,show m-8+j-m=-8+j by omega])]
    decide +kernel
  have g := reading x (m-8) 4 (w:=9) (k:=0) (by decide)
  rw [splitWord _ _ 8 1,s,show m-8+↑(8:Nat)=m by omega,
    show word x m 1=(x m).toNat by simp [word],show m-8+↑(4:Nat)+↑(0:Nat)=m-4 by omega] at g
  rw [←g]
  cases x m <;> decide +kernel

def duration (k : Nat) := 11*k+4

theorem Transit.exit (u : Transit x m k z) (h : Ready y m k) (a : Below x y m) :
    let j := m-3*↑k-4
    Below (run z 4) (run y (duration k)) j ∧ run z 4 j=x m := by
  obtain ⟨p,q,r⟩ := u.arrives h a
  refine ⟨?_,p.leave.trans r⟩
  intro i l
  rw [duration,run_add]
  exact (Sluice.ordinary z (m-3*↑k) 4).west (x:=run y (11*k)) q 4 (by decide) i (by omega)

end Rule30.Cable.Ferry
