import Rule30.WatchHeadRomTrial

/-!
Insert one literal program cell between the period-fifteen socket
and a new launch source. Both settings have a 32-tick strobe, but
they have different carry addresses. The lower reference uses an
alternating exterior and the actual machine uses the full tile bank.
-/

namespace Rule30.HeadEmitter
open Ruler (frame add origin same)
open HeadPilot (flat alternating)
open HeadContact (Train)
open HeadRom (Deck)
open Rotor.Front.Pair.Compass
open Packet (Has evolve)

def model (c : Bool) : Row := fun j =>
  if j= -2 then true else if j= -1 then c else flat j

def seed (c : Bool) (d : Deck) : Row := fun j =>
  if j<0 then model c j else HeadRom.seed d j

def live (c : Bool) (d : Deck) (s : Nat) := frame (seed c d) (32*s+1)

theorem left (c : Bool) : Center.Edge (model c) (-2) := by
  refine ⟨by rfl,?_⟩
  intro j h
  rw [model,if_neg (by omega),if_neg (by omega),flat,decide_eq_false (by omega)]

theorem first (c : Bool) (d : Deck) : Center.Edge (seed c d) (-2) := by
  refine ⟨by rfl,?_⟩
  intro j h
  rw [seed,if_pos (by omega),(left c).2 _ h]

theorem upper (c : Bool) (d : Deck) (t : Nat) (j : Int) (h : 0≤j) :
    frame (seed c d) t j=frame (HeadRom.seed d) t j := by
  apply same (a:=0) _ _ _ h
  intro i a
  rw [seed,if_neg (by omega)]

theorem exterior (c : Bool) (t : Nat) (j : Int) (h : 0≤j) :
    frame (model c) t j=frame flat t j := by
  apply same (a:=0) _ _ _ h
  intro i a
  rw [model,if_neg (by omega),if_neg (by omega)]

theorem lower (c : Bool) (d : Deck) (t : Nat) (j : Int) (h : j≤0) :
    frame (seed c d) t j=frame (model c) t j := by
  induction t generalizing j with
  | zero =>
    rw [origin,origin]
    by_cases z : j=0
    · rw [z];rfl
    rw [seed,if_pos (by omega)]
  | succ t ih =>
    by_cases z : j=0
    · rw [z,upper _ _ _ _ (by decide),HeadRom.lower _ _ _ (by decide),
        exterior _ _ _ (by decide)]
    rw [HeadPilot.tick,HeadPilot.tick,ih _ h,ih _ (by omega)]
    by_cases e : j= -1
    · rw [e,show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,
        ←ih 0 (by decide),upper _ _ _ _ (by decide),upper _ _ _ _ (by decide)]
      unfold localRule
      have f : (frame flat t 0 || frame flat t 1)=true := by
        rw [alternating _ _ (by decide),alternating _ _ (by decide),Bool.or_eq_true]
        simp only [decide_eq_true_iff]
        omega
      rw [(HeadRom.drive ..).2,HeadRom.lower _ _ _ (by decide),
        exterior c t 1 (by decide),f]
    rw [ih _ (by omega)]

def strip (c : Bool) : Nat := 0x55555555555555555555555500 + (if c then 512 else 0)

theorem start (c : Bool) : Has (model c) (-10) 96 (strip c) := by
  have f : ∀ i : Fin 96,model c (-10+↑i.val)=(strip c).testBit i.val := by
    cases c <;> decide +kernel
  exact fun i a => (f ⟨i,a⟩).symm

theorem window (c : Bool) (t : Nat) (a : t≤32) (j : Int) (lo : -10≤j) (hi : j≤0) :
    frame (model c) t j=(evolve (strip c) t).testBit (j+10).toNat := by
  have g := Quad.Glider.after (start c) t (m:=11) (by omega) (j+10).toNat (by omega)
  rw [show (-10:Int)+↑(j+10).toNat=j by omega] at g
  exact g.symm

theorem reset (c : Bool) (t : Nat) (p : t=4 ∨ t=32)
    (j : Int) (h : (if t=4 then -2 else -10)≤j) :
    frame (model c) t j=model c j := by
  by_cases z : 0≤j
  · rw [exterior _ _ _ z,alternating _ _ z,model,if_neg (by omega),if_neg (by omega),
      flat,Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
    omega
  rw [window c t (by omega) j (by split at h <;> omega) (by omega)]
  have q : ∀ i : Fin 11,(if t=4 then 8 else 0)≤i.val →
      (evolve (strip c) t).testBit i.val=model c (↑i.val-10) := by
    rcases p with rfl|rfl <;> cases c <;> decide +kernel
  have f := q ⟨(j+10).toNat,by omega⟩ (by dsimp only;split at h <;> split <;> omega)
  dsimp only at f
  rwa [show (↑(j+10).toNat:Int)-10=j by omega] at f

def train (c : Bool) : Train where
  seed := model c
  site := -2
  period := 4
  active := by decide
  start := left c
  ready := reset c 4 (Or.inl rfl)

theorem room (c : Bool) : 5≤(train c).distance 3 := by
  have g := (train c).value 3 1
  have h := ((train c).bounds 3).1
  change frame (model c) 32 (-2-↑((train c).distance 3))=true at g
  by_cases a : 5≤(train c).distance 3
  · exact a
  rw [reset _ _ (Or.inr rfl) _ (by simp;omega),(left c).2 _ (by omega)] at g
  exact False.elim (Bool.false_ne_true g)

def q (c : Bool) : Queue.Panel where
  e := train c
  i := 3
  room := room c

theorem period (c : Bool) : (q c).P=32 := rfl

theorem reference (c : Bool) (d : Deck) (s : Nat) (j : Int) (h : j≤(q c).source) :
    live c d s j=(q c).stream s j := by
  rw [(q c).fromSeed,live,lower _ _ _ _ (by change j≤ -4 at h;omega)]
  rfl

theorem advance (c : Bool) (d : Deck) (s n : Nat) :
    frame (live c d s) (32*n)=live c d (s+n) := by
  rw [live,←add,live,show 32*s+1+32*n=32*(s+n)+1 by omega]

end Rule30.HeadEmitter
