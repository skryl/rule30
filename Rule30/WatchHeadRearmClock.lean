import Rule30.WatchHeadRearmTable

/-! A stream indexes the initial western half-row. All later ticks
are ordinary Rule 30 updates. In particular a constant stream has no
per-round information. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm
open Packet Plan.Packed
open Watched.Control (push)

abbrev Modes := Nat → Bool

def pulse (s : Modes) (t : Nat) := signal (s (t/20)) (t%20)

def trace (s : Modes) : Nat → Nat → Watched.Control.Pair
  | 0,t => (pulse s t,false)
  | i+1,t => push (trace s i (t+1)).1 (trace s i t)

def west (s : Modes) (t i : Nat) := (trace s i t).1

def Lower (x : Row) (s : Modes) (t : Nat) :=
  ∀ i : Nat, x (-↑i)=west s t i

def Ready (x : Row) (s : Modes) (t : Nat) :=
  Lower x s t ∧ ∃ z∈states (s (t/20)) (t%20), Has x 1 13 z

def Armed (x : Row) (s : Modes) :=
  Lower x s 0 ∧ Has x 1 9 164

private theorem cancel (a b c : Bool) : localRule (localRule a b c) b c=a := by
  cases a <;> cases b <;> cases c <;> rfl

variable {x : Row} {s : Modes} {t z : Nat}

theorem Lower.atZero (h : Lower x s t) : x 0=pulse s t := h 0

theorem Lower.next (h : Lower x s t) (safe : pulse s t=false → x 1=false) :
    Lower (step x) s (t+1) := by
  intro i
  rw [step,show (-↑i:Int)-1= -↑(i+1:Nat) by omega,h,h]
  cases i with
  | zero =>
    rw [show (-↑(0:Nat):Int)+1=1 by decide]
    change localRule (localRule (pulse s (t+1)) (pulse s t) false) (pulse s t) (x 1)=_
    change _=pulse s (t+1)
    cases e : pulse s t with
    | false => rw [safe e,cancel]
    | true => simp [localRule]
  | succ i =>
    rw [show (-↑(i+1:Nat):Int)+1= -↑i by omega,h]
    exact cancel (west s (t+1) (i+1)) (west s t (i+1)) (west s t i)

theorem Armed.ready (h : Armed x s) : Ready x s 0 := by
  let extra (i : Nat) := x (10+i)
  have u : Has x (1+↑(9:Nat)) 4 (pack extra 4) := by
    intro i hi
    simp [pack_bit,hi,extra]
  have v := h.2.append u
  have a : ∀ i : Fin 16, join 1 9 164 i.val ∈ Watched.Control.A := by decide +kernel
  refine ⟨h.1,_,?_,v⟩
  rw [show 0%20=0 by decide,reset]
  exact a ⟨pack extra 4,pack_lt _ _⟩

private theorem bit (x : Row) (j : Int) : Has x j 1 (x j).toNat := by
  intro i hi
  rw [show i=0 by omega,Int.natCast_zero,Int.add_zero]
  cases x j <;> decide

private theorem advance (h : Lower x s t) (u : Has x 1 13 z) :
    Has (step x) 1 13 (extend (pulse s t) z (x 14)) := by
  have a := bit x 0
  rw [h.atZero] at a
  have b := u.append (bit x (1+↑(13:Nat)))
  have c := (a.append b).after (m:=13) 1 (by decide)
  intro i hi
  rw [extend,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact c _ hi

theorem Ready.next (h : Ready x s t) :
    Ready (step x) s (t+1) ∧ (s (t/20)=true → t%20=19 → Has (step x) 1 9 164) := by
  obtain ⟨l,z,hz,u⟩ := h
  obtain ⟨safe,_,cl⟩ := closed (s (t/20)) ⟨t%20,by omega⟩ z hz
  obtain ⟨cl',ret⟩ := cl (x 14)
  have forward := advance l u
  constructor
  · refine ⟨l.next (fun e => (u 0 (by decide)).symm.trans (safe e)),_,?_,forward⟩
    dsimp only at cl'
    rw [show (t%20+1)%20=(t+1)%20 by omega] at cl'
    by_cases e : (t+1)%20=0
    · rw [e,reset] at cl' ⊢
      exact cl'
    rw [show (t+1)/20=t/20 by omega]
    exact cl'
  intro a p i hi
  have eq : extend (pulse s t) z (x 14)%2^9=164 := ret a p
  rw [←eq,Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
  exact forward _ (by omega)

theorem Armed.all (h : Armed x s) (t : Nat) : Ready (run x t) s t := by
  induction t with
  | zero => exact h.ready
  | succ t ih => exact ih.next.1

theorem Armed.renew (h : Armed x s) (j : Nat) (a : s j=true) :
    Has (run x (20*(j+1))) 1 9 164 := by
  rw [show 20*(j+1)=20*j+19+1 by omega,run]
  exact (h.all (20*j+19)).next.2 (by rwa [show (20*j+19)/20=j by omega]) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Rearm
