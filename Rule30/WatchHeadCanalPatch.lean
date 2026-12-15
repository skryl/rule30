import Rule30.WatchHeadCanalFocus

/-! All slots use one fixed periodic western exterior, one blank
eastern exterior, and the same stationary detector. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch
open Compass.Pulse (Word)

def width (s : Slot) := (s.root+↑s.z.length+1-site s.n).toNat

def encode (select : Word → Slot) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := site (select w).n+1
  data w := List.ofFn fun i : Fin (width (select w)) =>
    (select w).row w (site (select w).n+1+↑i.val)

theorem placed (select : Word → Slot) (w : Word) :
    (encode select).row w=(select w).row w := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  let s := select w
  by_cases h : i≤site s.n
  · rw [if_pos (by change i<site s.n+1;omega),wall_read]
    change ground 0 (site s.n+1-i-1).toNat=s.row w i
    have a := s.back w (site s.n+1-i-1).toNat
    rwa [show site s.n-↑(site s.n+1-i-1).toNat=i by omega,eq_comm] at a
  rw [if_neg (by change ¬i<site s.n+1;omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show site (select w).n+1+↑(i-(site (select w).n+1)).toNat=i by unfold s at h;omega]
  rename_i a
  simp only [List.length_ofFn] at a
  change ¬(i-(site s.n+1)).toNat<width s at a
  unfold width at a
  have q := s.intactZero w i (by omega)
  rw [translate,blank _ _ (by omega)] at q
  rw [show (select w).row w i=false from q]
  simp [Period.read]

namespace Slot

theorem marked {p : Plan.Target} (s : Slot)
    (w v : Word) (a : Bool) (m : phase p.prog s.j=p.mark)
    (h : launch 0 w+s.u=launch s.j (a::v)) (hj : 4≤s.j) :
    Watched.alarm.eventually (s.row w) ↔ (s.clock w).Mark p.prog.size p.mark.val ((s.clock w).row s.u) := by
  have q : (s.clock w).State (p:=p.prog) ⟨p.mark,a::v⟩ s.u := ⟨s.j,m.symm,h⟩
  rw [←(s.clock w).mark (p:=p) q,(s.reading h hj).1]
  simp [Plan.Target.marked]

end Slot
end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch
