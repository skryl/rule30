import Rule30.CopperGuardReedRun

/-! One fixed station sees the first accepted word. No signal
before then, including the warmup before the first gate, is accepted. -/
namespace Rule30.Copper.GuardReed
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000

open Beam (waiting)

def Fits (T : Nat) (A : Int) := 32*↑T+20≤A ∧ (38+A+39*↑T)%143=126
def index (A : Int) := ((A-10)/13).toNat
def due (T : Nat) (A : Int) := T+2*A.toNat-5
def call (x : Row) (T : Nat) (A : Int) (k : Nat) := test (run x T) (A-7) k

variable {x : Row} {T U k : Nat} {A : Int}

theorem position (f : Fits T A) : start (index A)=A-7 := by
  unfold index start Fits at *
  omega

theorem west (f : Fits T A) (g : Rest (run x T) (A-7)) (u : U≤T) :
    Base (run x U) 13 (51+39*↑U) := by
  have q : Base (run (run x U) (T-U)) (A-7) 119 := by
    rw [←run_add,Nat.add_sub_of_le u]
    exact g.1
  have v := Back.past q
  intro i l
  rw [v i (by unfold Fits at f;omega)]
  exact same (by unfold Fits at f;omega)

theorem armed (f : Fits T A) (g : Rest (run x T) (A-7)) : Armed x (site 0) := by
  have z : Base x 13 51 := west f g (Nat.zero_le T)
  rw [show site 0=9 by decide]
  refine ⟨fun i l => ?_,?_⟩
  · rw [z i (by omega),show 47+(i-9)=51+(i-13) by omega]
  rw [word,word,word,word,word,z _ (by decide),z _ (by decide),
    z _ (by decide),z _ (by decide)]
  decide

theorem quiet (f : Fits T A) (g : Rest (run x T) (A-7)) : waiting x T :=
  fun _ v => (west f g (Nat.le_of_lt v)).quiet (by decide) (by omega)

theorem detects (f : Fits T A) (g : Rest (run x T) (A-7)) :
    Column.detects x ↔ ∃k,call x T A k := by
  have q := position f
  have e := alarm (n:=index A) (x:=run x T) (by rwa [q])
  rw [q] at e
  rw [Column.equivalence (armed f g)]
  unfold call
  rw [←e]
  constructor
  · rintro ⟨u,v⟩
    by_cases l : u<T
    · exact False.elim (quiet f g u l v)
    refine ⟨u-T,?_⟩
    rwa [←run_add,show T+(u-T)=u by omega]
  rintro ⟨u,v⟩
  exact ⟨T+u,by rwa [run_add]⟩

theorem received (f : Fits T A) (g : Rest (run x T) (A-7))
    (h : onset (run x T) (A-7) k) : first x (due T A+11*k+1) := by
  have q := position f
  have r := report (x:=run x T) (n:=index A) (k:=k) (by rwa [q]) (by rwa [q])
  have p := r.shift (quiet f g)
  rwa [show T+(11*k+(16+26*index A))=due T A+11*k+1 by
    unfold due;unfold start at q;omega] at p

theorem firstCall (f : Fits T A) (g : Rest (run x T) (A-7)) :
    Column.Heartbeat.breaks x (due T A) ↔ fires (run x T) (A-7) := by
  rw [Column.Heartbeat.first_miss (armed f g)]
  constructor
  · intro h
    obtain ⟨k,z⟩ := earliest ((detects f g).mp ((Column.equivalence (armed f g)).mpr h.rings))
    have a := h.unique (received f g z)
    rw [show k=0 by omega] at z
    exact z.1
  intro h
  exact received (k:=0) f g ⟨h,fun j l => by omega⟩

end Rule30.Copper.GuardReed
