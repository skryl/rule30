import Rule30.HiddenFollowRotorRead
import Rule30.HiddenFollowPairBridge
import Rule30.HiddenFollowPairAlarm

/-!
One ordinary initial row with two disjoint input masks. The first
intersection activates the returning gate. The empty case keeps the
same three raw bits cycling and keeps the physical station silent.
-/
namespace Rule30.HiddenFollow.Phase.Rotor.Gate
open HiddenTile
open Ruler (frame)
open Pair (Bits Initial)
open Bridge (Arrival)
open Grid.Revisit.PhaseCounter.Delay.Scan (Mark)

def link := [false,false,false,false,false,false,false,true]

def expand (f : Bits) : Bits := fun i => if i%9=0 then f (i/9) else false

def tape := place (Rotor.load rest) 7890 22 (link++[false])

def computer (f g : Bits) := Pair.Converter.install 7890 tape (expand f) (expand g)

variable {f g : Bits} {k : Nat}

theorem expanded (h : Initial f g k) : Initial (expand f) (expand g) (9*k) := by
  refine ⟨?_,?_⟩
  · rw [expand,expand,if_pos (by omega),if_pos (by omega),show 9*k/9=k by omega]
    exact h.1
  intro i l
  rw [expand,expand]
  split
  · exact h.2 _ (by omega)
  rfl

theorem laid (f g : Bits) : Cold (computer f g) 7890 22 (link++[false]) := by
  apply (cold (Rotor.load rest) 7890 22 (link++[false])).congr
  intro i l
  exact (Pair.Converter.west _ tape (expand f) (expand g) _ l).symm

theorem lower (f g : Bits) : Stock (computer f g) := by
  have v : Cold (computer f g) 837 126 [false] := (laid f g).skip
  refine ⟨(v.rephase (q:=24) (by decide)).1,fun n => ?_⟩
  apply ((prepared rest).2.2 n).congr
  intro i l
  rw [computer,Pair.Converter.west _ _ _ _ _ (by omega),tape,
    untouched _ _ _ _ _ (.inl (by rw [show distance (link++[false])=7890 by rfl];omega))]

theorem chosen (h : Initial f g k) : Hit (computer f g) (start k) := by
  have a : Arrival (computer f g) 7890 22 .low (744+340*(9*k)) :=
    Pair.Converter.active _ _ _ _ (expanded h)
  have b : Arrival (computer f g) 837 126 .high (744+340*(9*k)+5314) :=
    a.go (Path.take (laid f g))
  rw [show 744+340*(9*k)+5314=start k by unfold start;omega] at b
  refine ⟨lower f g,?_,b.2.1,?_⟩
  · intro i l
    exact (b.1 i l).rephase (by omega)
  have := b.2.2
  omega

theorem absent (h : ∀i,(f i && g i)=false) (t : Nat) : Quiet (computer f g) t := by
  refine ⟨lower f g,?_⟩
  have u (r : Nat) : Border (frame (computer f g) r) 7890 (22+r) := by
    apply Pair.Converter.absent
    intro i
    rw [expand,expand]
    split
    · exact h _
    rfl
  intro i _
  have v : Border (frame (computer f g) i) 837 (22+i+13*8) :=
    ((laid f g).wait (t:=i) (fun n _ => u n)).bottom (u i)
  exact v.rephase (by omega)

theorem detected (f g : Bits) :
    (∃t d, Mark (run (computer f g) t) station d) ↔ ∃i,(f i && g i)=true := by
  constructor
  · rintro ⟨t,d,u⟩
    by_cases h : ∃i,(f i && g i)=true
    · exact h
    exact False.elim ((absent (fun i => Bool.eq_false_iff.mpr (fun e => h ⟨i,e⟩)) t).dark
      (i:=station) (by decide) d u)
  rintro ⟨i,l⟩
  obtain ⟨r,a⟩ := Pair.least l
  exact ⟨date r,false,((chosen a).alarm.2.1 _).mpr rfl⟩

theorem continuous (h : ∀i,(f i && g i)=false) (n : Nat) :
    Cycle (frame (computer f g) (34*n)) 0 rest :=
  (absent h _).loop n (Nat.le_refl _)

theorem response (h : Initial f g k) :
    let x := computer f g
    (∀n,34*(n+1)≤start k → Cycle (frame x (34*n)) 0 rest) ∧
    run x (atGate k) (rail k+1539)=true ∧
    run x (atGate k+3) (rail k+1543)=false ∧
    run x (atGate k+4) (rail k+1543)=true ∧
    Path.Report x station (date k) false := by
  have u := chosen h
  exact ⟨u.quiet.loop,(contact u.contact).1,u.received,u.actual.2,u.alarm⟩

end Rule30.HiddenFollow.Phase.Rotor.Gate
