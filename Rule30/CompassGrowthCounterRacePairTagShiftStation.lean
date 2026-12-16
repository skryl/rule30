import Rule30.CompassGrowthCounterRacePairTagShiftWave

/-!
The station reads one complemented site twice per eleven ticks.
The same six cells give the first-empty test on every raw row.
The ordinary upper field carries a finite block of aligned pairs.
The optional western field reverses their read order permanently.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
open Queue.Flare (bit)
open Center.Reverse (word)

def slot (r : Nat) := 97+11*r
def block (n : Nat) := 13*(n+1)-2
def amount (n : Nat) := 2*(n+1)
def dry (n : Nat) := upper (amount n)
def wet (n k : Nat) := Race.seed (k+1) (amount n)
def read (z : Row) := !z 8
def detector : Detector := ⟨6,[false,true,false,false,false,false],by decide⟩
def Quiet (z : Row) (d : Nat) := ∀t<d,¬detector.fires (run z t)

theorem fires (z : Row) : detector.fires z ↔ Nand.endNow z := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩,h ⟨3,by decide⟩,
      h ⟨4,by decide⟩,h ⟨5,by decide⟩⟩
  rintro ⟨a,b,c,d,e,f⟩ ⟨i,hi⟩
  change i<6 at hi
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega with rfl|rfl|rfl|rfl|rfl|rfl
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  exact f

variable {n k i j t d : Nat} {z : Row}

theorem last_slot (n : Nat) : slot (4*block n)=finish (amount n) := by
  unfold finish amount slot block;omega

theorem gate_slot (k : Nat) : slot (2*block k)+2=change (k+1) := by
  unfold slot block change;omega

theorem dry_first (n : Nat) :
    detector.fires (run (dry n) (slot (4*block n))) ∧ Quiet (dry n) (slot (4*block n)) := by
  rw [last_slot]
  exact ⟨(fires _).mpr (packet _),fun _ l p => absent _ l ((fires _).mp p)⟩

theorem dry_reads (a : i<4*block n) :
    read (run (dry n) (slot i))=true ∧ read (run (dry n) (slot i+1))=false := by
  have l : slot i+11≤finish (amount n) := by rw [←last_slot];unfold slot;omega
  unfold finish at l
  rw [read,read,dry,before _ _ (by unfold head;omega),before _ _ (by unfold head;omega),
    periodic,periodic,Queue.Flare.same (j:=85) (by unfold slot;omega),
    Queue.Flare.same (i:=12+39*↑(slot i+1:Nat)+8) (j:=124) (by unfold slot;omega)]
  decide

theorem first_reads (h : k≤n) (l : i<2*block k) :
    read (run (wet n k) (slot i))=true ∧ read (run (wet n k) (slot i+1))=false := by
  have p := gate_slot k
  unfold slot at p
  rw [read,read,wet,above _ _ _ (by unfold right slot;omega),
    above _ _ _ (by unfold right slot;omega)]
  exact dry_reads (n:=n) (by unfold block at *;omega)

theorem first_shift (h : k≤n) :
    let t := slot (2*block k)
    read (run (wet n k) t)=false ∧ read (run (wet n k) (t+1))=true := by
  have l := gate_slot k
  have g : k+1<amount n := by unfold amount;omega
  dsimp only [read,wet]
  rw [beneath g (by omega) (by decide),beneath g (by omega) (by decide)]
  have a := Race.trace (k+1) (t:=slot (2*block k)) (d:=2) (by decide) l 7 (by decide)
  have b := Race.trace (k+1) (t:=slot (2*block k)+1) (d:=1) (by decide)
    (by omega) 8 (by decide)
  rw [show (17:Int)-↑(2:Nat)-↑(7:Nat)=8 by decide] at a
  rw [show (17:Int)-↑(1:Nat)-↑(8:Nat)=8 by decide] at b
  rw [a,b];decide +kernel

theorem secure (a : Beacon.Armed z 0) (t : Nat) :
    Cancel.Held (run z t) (t%11) := by
  have g := a.live.protected a.held t
  refine ⟨g.1,?_⟩
  rw [Cancel.limit,Nat.testBit_or]
  rw [Bool.or_eq_true];exact .inl g.2

theorem protected_reads (a : Beacon.Armed z 0) (e : t%11=9) :
    read (run z t)=false ∧ read (run z (t+1))=true := by
  have p := secure a t
  rw [e] at p
  have q := (held_loaded p).next
  have v := (held_loaded p).head
  rw [read,read,v,run,q.eight]
  decide

theorem later_reads (h : k≤n) (l : 2*block k≤i) :
    read (run (wet n k) (slot i))=false ∧ read (run (wet n k) (slot i+1))=true := by
  by_cases e : i=2*block k
  · subst i;exact first_shift h
  obtain ⟨d,g⟩ := Nat.exists_eq_add_of_le (show change (k+1)≤slot i by
    have := gate_slot k;unfold slot at *;omega)
  rw [g,Nat.add_assoc,run_add,run_add _ (change _) _]
  exact protected_reads (armed (by unfold amount;omega : k+1<amount n))
    (by unfold change slot at g;omega)

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
