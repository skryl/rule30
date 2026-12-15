import Rule30.CompassQueueFlarePromote

/-! One encoder for both branches. The depth is the input length
minus one. The three retained symbols are wired from the last, first,
and last input positions, independently of their values. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Relay
open Pulse (Word)
open Back (ahead)

def install (t : Nat) (w : Word) :=
  Back.prepare (board (8*t) w) (ahead t+43) t

def size (t : Nat) := 44+103*t

def code : Encoding where
  left := Rounds.left
  right := Watched.code.right
  start _ := site 0
  data w := List.ofFn fun i : Fin (size (w.length-1)) =>
    install (w.length-1) (wire w) (site 0+↑i.val)

theorem armed (m : Nat) (b : Bool) :
    Armed (install (depth m) (after m b)) (site 0) :=
  Back.armed (t:=depth m) (ready _ _) (blank _ _ _)

private theorem encoded (w : Word) {t : Nat} {v : Word}
    (l : w.length-1=t) (e : wire w=v.take 3)
    (z : ∀ i≥ahead t+43,board (8*t) v i=false) : code.row w=install t v := by
  have a : Armed (install t v) (site 0) := Back.armed (t:=t) (ready _ _) z
  have u : install t (wire w)=install t v := by
    rw [e,install,install,board,board,fuel,fuel,upper,upper,List.take_take,Nat.min_self]
  funext i
  rw [Encoding.row]
  dsimp only [code]
  rw [l,u]
  split
  · rename_i h
    rw [a.1 i h]
    simp only [Rounds.left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    exact same (by omega)
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    rw [show site 0+↑(i-site 0).toNat=i by omega]
  rename_i h
  rw [List.length_ofFn] at h
  rw [install,(Back.earlier z t).2 i (by unfold ahead site size at *;omega)]
  simp [Watched.code,Period.read]

theorem placed (m : Nat) (b : Bool) : code.row (tape m b)=install (depth m) (after m b) :=
  encoded _ (by rw [length];omega) (wired m b) (blank _ _ _)

theorem vacant : ¬Prefix.alarm.eventually (code.row []) := by
  have z (i : Int) (h : ahead 0+43≤i) : board 0 [] i=false := by
    obtain ⟨k,rfl⟩ : ∃ k : Nat,i=site 0+18+↑k :=
      ⟨(i-(site 0+18)).toNat,by unfold ahead site at *;omega⟩
    rw [retained 0 [] k]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : upper []<2^25)
      (Nat.pow_le_pow_right (by decide) (by unfold ahead site at *;omega)))
  rw [Prefix.hears,encoded [] (t:=0) (v:=[]) rfl rfl z]
  exact empty 0

theorem arrivalRow (m : Nat) (b : Bool) :
    run (code.row (tape m b)) (depth m)=board (8*depth m) (after m b) := by
  rw [placed]
  exact (Back.earlier (blank _ _ _) _).1

theorem quiet (m : Nat) (b : Bool) (u : Nat) (h : u<depth m) :
    ¬Prefix.alarm.fires (run (code.row (tape m b)) u) := by
  rw [placed,Prefix.fires]
  exact Back.quiet (t:=depth m) (ready _ _).1 (blank _ _ _) u h

theorem firstHit (m : Nat) : first (code.row (tape m true)) (205+209*depth m) := by
  rw [placed,show 205+209*depth m=depth m+(205+26*(8*depth m)) by omega]
  exact Back.shifted (t:=depth m) (ready _ _).1 (blank _ _ _) (sent ..)

theorem suppressed (m : Nat) : ¬Prefix.alarm.eventually (code.row (tape m false)) := by
  rw [placed,Prefix.hears,install,ahead,Back.eventual (t:=depth m) (ready _ _).1 (blank _ _ _)]
  exact sheltered _ _

theorem changed (m : Nat) :
    let y := run (code.row (tape m true)) (depth m+12)
    first y (193+208*depth m) ∧ first (Copy.flip y (48+104*↑(depth m))) (545+208*depth m) := by
  dsimp only
  rw [run_add,arrivalRow,show 48+104*↑(depth m)=site (8*depth m)+39 by unfold site;omega,
    show 208*depth m=26*(8*depth m) by omega]
  exact difference ..

theorem physical (m : Nat) :
    let x := code.row (tape m true)
    run x (depth m+11) (47+104*↑(depth m))=true ∧
    run x (depth m+12) (48+104*↑(depth m))=false := by
  dsimp only
  rw [run_add,run_add,arrivalRow,show 47+104*↑(depth m)=site (8*depth m)+38 by unfold site;omega,
    show 48+104*↑(depth m)=site (8*depth m)+39 by unfold site;omega]
  exact ⟨(contrast ..).2.1,(contrast ..).2.2.1⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Relay
