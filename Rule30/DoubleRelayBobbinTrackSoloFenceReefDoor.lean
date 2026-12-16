import Rule30.DoubleRelayBobbinTrackSoloFenceReefMux

/-! One input site before the cap. The same live bit is handed on after six ticks, whatever lies to its east. Every handoff can be edited independently. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Door
open Packet
open Plan.Packed (pack pack_bit pack_lt join)
variable {x : Row} {d : Int} {q : Bool}

/-- The stock phase immediately before a cap. The switch is two
places east of d and everything strictly east of it is arbitrary. -/
structure At (x : Row) (d : Int) (q : Bool) : Prop where
  west : ∀i<d+2,x i=stock (i-d-3)
  live : x (d+2)=q

def overwrite (x : Row) (d : Int) (q : Bool) : Row :=
  fun i => if i=d+2 then q else x i

theorem At.edit (h : At x d q) (b : Bool) : At (overwrite x d b) d b :=
  ⟨fun i e => (if_neg (show i≠d+2 by omega)).trans (h.west i e),by simp [overwrite]⟩

theorem At.far (h : At x d q) {t : Nat} {i : Int} (l : i+t<d+2) :
    run x t i=stock (i-d-3+3*↑t) := by
  induction t generalizing i with
  | zero => simpa [run] using h.west _ (by omega)
  | succ t ih =>
    rw [run,step,ih (by omega),ih (by omega),ih (by omega),
      show i-1-d-3+3*↑t=i-d-3+3*↑t-1 by omega,
      show i+1-d-3+3*↑t=i-d-3+3*↑t+1 by omega,rule]
    congr 1
    omega

private def inp (b : Bool) (u : Nat) := join 1 14 0x1e5a (join 1 1 b.toNat u)

private theorem packet (h : At x d q) : ∃u : Fin 8,Has x (d-12) 18 (inp q u.val) := by
  have w : Has x (d-12) 14 0x1e5a := by
    intro i e
    rw [h.west _ (by omega),show d-12+↑i-d-3=↑i-15 by omega]
    exact (show ∀j : Fin 14,(0x1e5a:Nat).testBit j.val=stock (↑j.val-15)
      by decide +kernel) ⟨i,e⟩
  have s : Has x (d+2) 1 q.toNat := by
    intro i e
    rw [show i=0 by omega,show d+2+↑(0:Nat)=d+2 by omega,h.live]
    cases q <;> rfl
  let f (i : Nat) := x (d+3+i)
  have c : Has x (d+2+↑(1:Nat)) 3 (pack f 3) := by
    intro i e
    rw [pack_bit,decide_eq_true e,Bool.true_and,show d+2+↑(1:Nat)=d+3 by omega]
  have a := s.append c
  rw [show d+2=d-12+↑(14:Nat) by omega] at a
  exact ⟨⟨pack f 3,pack_lt f _⟩,w.append a⟩

private def image (q : Bool) := if q then 0x2f else 0x0f

private theorem stepCheck : ∀(q : Bool) (u : Fin 8),
    agree 6 (evolve (inp q u.val) 6) (image q)=true := by decide +kernel

theorem At.step (h : At x d q) : At (run x 6) (d-3) q := by
  obtain ⟨u,k⟩ := packet h
  have a := (k.after (m:=6) 6 (by decide)).replace (by decide) (stepCheck q u)
  rw [show d-12+↑(6:Nat)=d-6 by omega] at a
  constructor
  · intro i e
    by_cases l : i<d-6
    · rw [h.far (by omega)]
      exact cycle (by omega)
    have f := a (i-d+6).toNat (by omega)
    rw [show d-6+↑(i-d+6).toNat=i by omega] at f
    rw [←f,show i-(d-3)-3=↑(i-d+6).toNat-6 by omega]
    have z : (i-d+6).toNat<5 := by omega
    exact (show ∀(b : Bool)(j : Fin 5),(image b).testBit j.val=stock (↑j.val-6)
      by decide +kernel) q ⟨_,z⟩
  have f := a 5 (by decide)
  rw [show d-6+↑(5:Nat)=d-3+2 by omega] at f
  rw [←f]
  cases q <;> rfl

theorem At.relay (h : At x d q) (k : Nat) : At (run x (6*k)) (d-3*k) q := by
  induction k with
  | zero => simpa [run] using h
  | succ k ih =>
    rw [show 6*(k+1)=6*k+6 by omega,show d-3*↑(k+1)=d-3*↑k-3 by omega,run_add]
    exact ih.step

/-- Samples just before the next gate. At d−1 the six-bit trace
is 100q0(!q) with the earlier sample written first. -/
def profile (q : Bool) (j : Nat) : Bool :=
  (if q then (9:Nat) else 33).testBit j

theorem At.profile (h : At x d q) {t : Nat} (l : t<6) :
    run x t (d-1)=Door.profile q t := by
  obtain ⟨u,k⟩ := packet h
  have a := k.after (m:=12-t) t (by omega) (11-t) (by omega)
  rw [show d-12+↑t+↑(11-t)=d-1 by omega] at a
  rw [←a]
  exact (show ∀(b : Bool)(v : Fin 8)(j : Fin 6),
    (evolve (inp b v.val) j.val).testBit (11-j.val)=Door.profile b j.val
    by decide +kernel) q u ⟨t,l⟩

theorem At.contacts (h : At x d q) : run x 4 d=(!q) ∧ run x 5 (d-4)=false ∧
    run x 4 (d-3)=true ∧ run x 6 (d-1)=q := by
  obtain ⟨u,k⟩ := packet h
  have p := k.after (m:=9) 4 (by decide) 8 (by decide)
  rw [show d-12+↑(4:Nat)+↑(8:Nat)=d by omega] at p
  have e := h.step.live
  rw [show d-3+2=d-1 by omega] at e
  refine ⟨?_,?_,?_,e⟩
  · rw [←p]
    exact (show ∀(b : Bool)(v : Fin 8),(evolve (inp b v.val) 4).testBit 8=(!b)
      by decide +kernel) q u
  · rw [h.far (by omega),show d-4-d-3+3*↑(5:Nat)=8 by omega];rfl
  rw [h.far (by omega),show d-3-d-3+3*↑(4:Nat)=6 by omega];rfl

theorem At.pair (h : At x d q) : run x 1 d=false ∧ run x 2 d=(!q) := by
  have a : run x 1 d=false := by
    rw [h.far (by omega),show d-d-3+3*↑(1:Nat)=0 by omega];rfl
  have b : run x 1 (d+1)=(!q) := by
    rw [run,run,Rule30.step,Int.add_sub_cancel,show d+1+1=d+2 by omega,h.live,
        h.west d (by omega),h.west _ (by omega),show d-d-3= -3 by omega,
        show d+1-d-3= -2 by omega]
    cases q <;> rfl
  refine ⟨a,?_⟩
  change Rule30.step (run x 1) d=_
  rw [Rule30.step,a,b,h.far (by omega),show d-1-d-3+3*↑(1:Nat)= -1 by omega]
  cases q <;> rfl

theorem At.double (h : At x d true) : run x 1 (d+2)=true := by
  rw [run,run,Rule30.step,show d+2-1=d+1 by omega,h.live,h.west _ (by omega),
      show d+1-d-3= -2 by omega]
  simp [localRule];rfl

theorem At.close (h : At x d q) : run x 5 (d-3)=true := by
  obtain ⟨u,k⟩ := packet h
  have a := k.after (m:=5) 5 (by decide) 4 (by decide)
  rw [show d-12+↑(5:Nat)+↑(4:Nat)=d-3 by omega] at a
  rw [←a]
  exact (show ∀(b : Bool)(v : Fin 8),(evolve (inp b v.val) 5).testBit 4=true
    by decide +kernel) q u

end Door

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
