import Rule30.CopperGuardReelResult

/-! Causal diagnostics only. At the turn, replace both live values
without changing the gate, the corridor or any other cell. A westward
cone calculation preserves the freely chosen new pair. -/
namespace Rule30.Copper.GuardReel
open Rotor.Front.Pair.Compass.Queue.Flare
open Center (word_bit)
open Center.Reverse (word short crop)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 1300000
open GuardReed
open Packet (Has evolve)
open Plan.Packed (join)
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Ruler (frame)

open Quick.Seven.Library.Steer.Back (restore)

namespace Socket
variable (s : Socket) (a b u v : Bool)

def instant := s.time+s.h a
def coastTime := s.travel-s.h a
def left := s.lower a+↑(s.h a)
def right := s.upper-↑(s.h a)
def row := run (s.seed a b) (s.instant a)
def edit := Dart.put (Dart.put (s.row a b) (s.right a) u) (s.left a) (!v)

theorem times : s.instant a+s.coastTime a=s.contact := by
  have w := s.limit a
  unfold instant coastTime contact h;omega

theorem whereAt :
    s.right a=s.station+14+↑(s.coastTime a) ∧
    s.right a-2≤s.left a ∧ s.left a<s.right a := by
  have w := s.limit a
  have p := s.positive a
  unfold right left lower upper coastTime h;omega

theorem turnBand : Dart.Band (s.row a b) (s.left a) (s.right a) a b := by
  rw [row,instant,run_add,s.installed]
  exact s.tips a b _ (Nat.le_refl _)

theorem ordinary : s.edit a b a b=s.row a b := by
  funext i
  rw [edit,Dart.put]
  split
  · subst i;exact (s.turnBand a b).2.1.symm
  rw [Dart.put]
  split
  · subst i;exact (s.turnBand a b).1.symm
  rfl

theorem edited : Dart.Band (s.edit a b u v) (s.left a) (s.right a) u v := by
  have q := s.whereAt a
  refine ⟨?_,?_,?_⟩
  · rw [edit,Dart.put,if_neg (by omega),Dart.put,if_pos rfl]
  · rw [edit,Dart.put,if_pos rfl]
  intro i l r
  rw [edit,Dart.put,if_neg (by omega),Dart.put,if_neg (by omega),(s.turnBand a b).2.2 _ l r]

theorem unchangedLeft (i : Int) (l : i<s.left a) : s.edit a b u v i=s.row a b i := by
  have q := s.whereAt a
  rw [edit,Dart.put,if_neg (by omega),Dart.put,if_neg (by omega)]

theorem clear (i : Int) (l : s.station+12-↑(s.coastTime a)≤i) (r : i<s.left a) :
    s.edit a b u v i=false := by
  have w := s.limit a
  have p : s.h a≤s.travel := by unfold h;omega
  rw [s.unchangedLeft _ _ _ _ _ r,row,instant,run_add,s.installed,board,Beam.translate,patch,
    (restore (s.actual a b)).2 _ p _ (by unfold upper;unfold coastTime at l;omega),
    blank,(restore (s.unchanged a b)).1,turn,if_pos (by unfold left lower at r;omega)]

theorem stockSafe : Stop.Shield (run (s.edit a b u v) (s.coastTime a)) s.station := by
  have q := s.whereAt a
  intro i l
  have e : run (s.edit a b u v) (s.coastTime a) i=run (s.row a b) (s.coastTime a) i :=
    light_cone (fun j _ r => s.unchangedLeft a b u v _ (by omega))
  rw [e,row,←run_add,s.times]
  exact (s.fitted a b).1 i l

theorem projected : Fresh (run (s.edit a b u v) (s.coastTime a)) (s.station+14) u v := by
  let m := s.station+12-↑(s.coastTime a)
  let y : Row := fun i => if i<m then false else s.edit a b u v i
  have q := s.whereAt a
  have k (i : Int) (l : m≤i) : y i=s.edit a b u v i := if_neg (by omega)
  have r : Dart.Band y (s.left a) (s.right a) u v := by
    have z := s.edited a b u v
    unfold m at k
    exact ⟨(k _ (by omega)).trans z.1,(k _ (by omega)).trans z.2.1,
      fun i l r => (k _ (by omega)).trans (z.2.2 i l r)⟩
  have w (i : Int) (l : i<s.left a) : y i=false := by
    by_cases p : i<m
    · exact if_pos p
    exact (k i (by omega)).trans (s.clear a b u v i (by unfold m at p;omega) l)
  have z := (coast (loose r w q.2.1 q.2.2) (s.coastTime a)).2
  have g (i : Int) (l : s.station+12≤i) :
      run y (s.coastTime a) i=run (s.edit a b u v) (s.coastTime a) i :=
    light_cone (fun j f _ => k j (by unfold m;omega))
  rw [show s.right a-↑(s.coastTime a)=s.station+14 by omega,Fresh,
      g _ (by omega),g _ (by omega),g _ (by omega)] at z
  exact z

theorem trial : Stop.Gate (run (s.edit a b u v) (s.coastTime a)) s.station u v :=
  ⟨s.stockSafe a b u v,s.projected a b u v⟩

end Socket

end Rule30.Copper.GuardReel
