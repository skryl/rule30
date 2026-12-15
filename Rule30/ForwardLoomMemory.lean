import Rule30.ForwardLoomRegisterValve

/-! A second register mode. Its data site is high in both cases.
The adjacent memory cell decides whether this pulse meets a cutoff,
even with the entire upper continuation free. -/
namespace Rule30.ForwardLoom.Memory
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit words_equal)
open Center.Reverse (word short)
open Register (clip)
open Valve (join aligned probe At)

def value (b : Bool) := 0x2478+4096*b.toNat
def act (b : Bool) := 120+256*b.toNat

def Loaded (x : Row) (n : Nat) (b : Bool) :=
  Base x (site n) 47 ∧ word x (site n) 14=value b

def due (n : Nat) := 22+flightTime n

variable {x : Row} {n k : Nat} {b : Bool}

theorem Loaded.armed (h : Loaded x n b) : Armed x (site n) :=
  ⟨h.1,by rw [←clip _ _ (by decide : 4≤14),h.2];cases b <;> decide⟩

theorem Loaded.read (h : Loaded x n b) :
    x (site n+11)=false ∧ x (site n+12)=b ∧ x (site n+13)=true := by
  rw [←show (word x (site n) 14).testBit 11=x (site n+11) from word_bit _ _ (by decide),
    ←show (word x (site n) 14).testBit 12=x (site n+12) from word_bit _ _ (by decide),
    ←show (word x (site n) 14).testBit 13=x (site n+13) from word_bit _ _ (by decide),h.2]
  cases b <;> decide

private theorem projection (h : Armed x (site n)) (k : Nat) :
    word (run x 11) (site n) k=Rounds.cycle (word x (site n) (k+11))%2^k := by
  let y := word x (site n) (k+11)
  have p := Rounds.armed n (y:=y) ((clip _ _ (show 4≤k+11 by omega)).trans h.2)
  rw [Rounds.cycle,←Rounds.packed (Rounds.path p (Rounds.initial n y) (by decide : 11≤11)) k]
  apply words_equal
  intro i hi
  apply light_cone
  intro r _ hr
  by_cases u : r<site n
  · rw [h.1 _ u,p.1 _ u]
  obtain ⟨j,rfl⟩ : ∃ j : Nat,r=site n+↑j := ⟨(r-site n).toNat,by omega⟩
  rw [Rounds.initial n y j,word_bit _ _ (by omega)]

private theorem checked : ∀ b : Bool, ∀ i : Fin 64,
    Rounds.cycle (value b+16384*i.val)%512=act b ∧
    Rounds.cycle (act b+512*i.val)%16=(if b then 0 else 8) := by decide +kernel

theorem Loaded.next (h : Loaded x n b) :
    word (run x 11) (site n) 9=act b := by
  let y := word x (site n) 20
  have z : y%16384=value b := (clip x _ (by decide : 14≤20)).trans h.2
  have e : y<1048576 := short ..
  rw [projection h.armed,show word x (site n) (9+11)=value b+16384*(y/16384)
    from show y=_ by omega]
  exact (checked b ⟨y/16384,by omega⟩).1

theorem Loaded.waiting (h : Loaded x n b) : Armed (run x 11) (site n) := by
  apply h.armed.rearmed
  rw [←clip _ _ (by decide : 4≤9),h.next]
  cases b <;> decide

theorem Loaded.last (h : Loaded x n b) :
    word (run (run x 11) 11) (site n) 4=(if b then 0 else 8) := by
  let y := word (run x 11) (site n) 15
  have z : y%512=act b := (clip _ _ (by decide : 9≤15)).trans h.next
  have e : y<32768 := short ..
  rw [projection h.waiting,show word (run x 11) (site n) (4+11)=act b+512*(y/512)
    from show y=_ by omega]
  exact (checked b ⟨y/512,by omega⟩).2

theorem Loaded.first (h : Loaded x n b) :
    ¬low x (site n) 0 ∧ (low x (site n) 1 ↔ b=true) := by
  constructor
  · exact fun g => h.armed.aperture.mpr g h.waiting.2
  rw [low,run_add,run_add,←h.waiting.aperture,h.last]
  cases b <;> decide

theorem sync (n : Nat) : aligned (n+1) (due n+11) := by
  dsimp [aligned,due,flightTime]
  omega

theorem Loaded.route (h : Loaded x (n+1) b) :
    (probe.eventually (join x (due n+11)) ↔ b=true) ∧
    (b=true → At (join x (due n+11)) (due n)) := by
  have h1 (u : b=true) : At (join x (due n+11)) (due n) := by
    apply (Valve.threshold h.armed (sync n) _).mpr
    exact ⟨1,⟨h.first.2.mpr u,fun i hi => by rw [show i=0 by omega];exact h.first.1⟩,
      rfl,by omega⟩
  refine ⟨⟨?_,fun u => ⟨_,(h1 u).1⟩⟩,h1⟩
  intro g
  obtain ⟨k,e,f⟩ := (Valve.heard h.armed (sync n)).mp g
  dsimp [due] at f
  rcases show k=0 ∨ k=1 by omega with rfl|rfl
  · exact False.elim (h.first.1 e)
  exact h.first.2.mp e

end Rule30.ForwardLoom.Memory
