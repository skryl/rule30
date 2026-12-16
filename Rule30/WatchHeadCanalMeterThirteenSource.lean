import Rule30.WatchHeadCanalMeterThirteenVerdict

/-! Two autonomous orbits. The marked source produces a real
release on lap 220 + 129 n. Every other diagnostic assignment
preserves both oscillators, including the unedited negative. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen
open Packet

def distance (n : Nat) := 13*n+11
def laps (n : Nat) := 129*n+220
def source (n : Nat) (a : Bool) := Anthem.board (distance n) a
def diagnostic (n : Nat) (u : Anthem.Choices) := Anthem.path (distance n) u

variable {x : Row} (n : Nat)

theorem dock (p : Lower x 41 10) : Lower x 0 11 ∧ Has x 1 5 22 := by
  have e : ∀i : Fin 5,(22:Nat).testBit i.val=ground 10 (40-i.val) := by decide +kernel
  refine ⟨p.west,fun i l => ?_⟩
  rw [show (1:Int)+↑i=41-↑(40-i:Nat) by omega,p]
  exact e ⟨i,l⟩

theorem installed (a : Bool) : Admitted (source n a) := by
  have p : Lower (source n a) (site (distance n)) 0 := lower _ _ _
  have v := Fork.westward p (distance n-1)
  rw [show site (distance n)-41*↑(distance n-1:Nat)=41 by unfold site distance;omega] at v
  have h := dock (v.phase (by unfold distance;omega))
  exact ⟨h.1,.inr ⟨22,by decide,h.2⟩⟩

theorem positive : Released (source n true) (laps n) := by
  have q := Anthem.packet (distance n)
  have h := (deliver q.1 q.2 (distance n)).1
  rw [show site (distance n)-41*↑(distance n)=0 by unfold site;omega] at h
  obtain ⟨j,e,r⟩ := (installed n true).released h
  rwa [show laps n=j by unfold distance laps at *;omega]

theorem safe (u : Anthem.Choices) (v : u≠Anthem.allHigh) (i : Nat) :
    Lower (diagnostic n u i) 0 (11+i) := by
  have p := Fork.westward (Anthem.stays (distance n) u v i) (distance n)
  rw [show site (distance n)-41*↑(distance n)=0 by unfold site;omega] at p
  exact p.phase (by unfold distance;omega)

theorem negative : Active (source n false) := by
  have h := (installed n false).verdict.1
  apply (installed n false).active
  intro k v
  obtain ⟨i,e⟩ := h.mpr ⟨k,v⟩
  have z := Anthem.negative (distance n) (distance n) i
  rw [show site (distance n)-41*↑(distance n)=0 by unfold site;omega] at z
  exact z e

theorem verdict (u : Anthem.Choices) :
    ((∃t,alarm (diagnostic n u) t) ↔ u=Anthem.allHigh) ∧
    ((∃t,Meter.alarm (diagnostic n u) t) ↔ u=Anthem.allHigh) := by
  by_cases h : u=Anthem.allHigh
  · rw [h,diagnostic,Anthem.genuine]
    have r := (positive n).2.2.2
    exact ⟨iff_of_true ⟨_,r.2.1.1⟩ rfl,iff_of_true ⟨_,r.2.2.2.1⟩ rfl⟩
  exact ⟨iff_of_false (fun ⟨_,p⟩ => dormant (fun j _ => safe n u h j 11) p) h,
    iff_of_false (fun ⟨_,p⟩ => quiet (fun j _ => safe n u h j 26) p) h⟩

theorem result (a : Bool) :
    ((∃t,alarm (run (source n a)) t) ↔ Anthem.marked a) ∧
    ((∃t,Meter.alarm (run (source n a)) t) ↔ Anthem.marked a) ∧
    (Binary.Report (Anthem.sender (distance n) a) Anthem.shape 1 1 0 ↔ Anthem.marked a) := by
  have s := verdict n (Anthem.real a)
  rw [diagnostic,Anthem.ordinary,show Anthem.real a=Anthem.allHigh ↔ a=true by cases a <;> decide] at s
  rw [Anthem.tag]
  exact ⟨s.1,s.2,Anthem.start _ _⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter.Thirteen
