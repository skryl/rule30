import Rule30.CompassBellCrestTempoFieldTapMove

/-! The receiver uses one single opening word, independent of the
program, phase and tap polarity. All variation enters at the gate. -/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Tap
open Rule30.Rotor.Front.Pair.Compass.Queue
open Flare
open Five.Stock (flip)

def endWord (n : Nat) := Key.destination (fun _ => false) 0 n false

theorem opened (n : Nat) : Key.Open (endWord n) n false := by
  have h := Key.opens (fun _ => false) 0 n false
  rwa [(Key.reaches ..).1] at h

theorem guard (n : Nat) : endWord n (Key.tap n-1)=false := by
  rw [endWord,Key.destination,if_neg (by unfold Key.tap;omega),if_pos (by omega),
    show (Key.tap n-1-Key.address n).toNat=16 by unfold Key.tap;omega]
  decide +kernel

def place (n k : Nat) := Key.tap n-1+↑k

def wire (n : Nat) : Nat → Row
  | 0 => endWord n
  | k+1 => Exit.paint (place n (k+1)) (wire n k)

def Shell (x : Row) (n k : Nat) := ∀i<place n k,x i=wire n k i
def Route (x : Row) (n : Nat) (p e : Bool) :=
  Shell x n 3 ∧ Strip x (Key.tap n+2) 11 (pad p e)
def Active (x : Row) (n : Nat) (c h : Bool) :=
  Shell x n 2 ∧ Strip x (Key.tap n+1) 7 (port c h)
def Last (x : Row) (n : Nat) (v : Nat) :=
  Shell x n 1 ∧ Strip x (Key.tap n) 7 v

variable {x : Row} {n k v : Nat} {p e c h : Bool}

theorem Shell.ready (s : Shell x n (k+1)) :
    Exit.Fitted x (place n (k+1)) (wire n k) := by
  intro i hi
  rw [s i hi,wire]

theorem Shell.next (s : Shell x n (k+1)) : Shell (run x 8) n k := by
  have g := s.ready.next
  rwa [show place n (k+1)-1=place n k by unfold place;omega] at g

theorem Shell.alter (s : Shell x n k) {i : Int} (l : place n k≤i) :
    Shell (flip x i) n k := by
  intro u hu
  rw [Five.Stock.flip,if_neg (by omega),s u hu]

theorem Shell.opening (s : Shell x n 0) (l : x (Key.tap n-1)=false) :
    Key.Open x n false := by
  apply Key.preserved (opened n)
  intro i hi
  by_cases a : i<Key.tap n-1
  · exact s i (by unfold place;omega)
  rw [show i=Key.tap n-1 by omega,l,guard]

theorem Last.endAt (s : Last x n v) (r : v<128) (l : v.testBit 0=false) :
    Key.Open (run x 8) n false ∧ run x 8 (Key.tap n)=issue v := by
  have a := s.1.ready.last
  rw [show place n 1=Key.tap n by unfold place;omega] at a
  have u : Ready x (Key.tap n) v := ⟨a,s.2⟩
  obtain ⟨z,b⟩ := u.issue r l
  exact ⟨s.1.next.opening z,b⟩

theorem Active.ready (a : Active x n c h) : Ready x (Key.tap n+1) (port c h) := by
  have g := a.1.ready.last
  rw [show place n 2=Key.tap n+1 by unfold place;omega] at g
  exact ⟨g,a.2⟩

theorem Active.last (a : Active x n c h) :
    ∃ v<128,Last (run x 8) n v ∧ final c h v := by
  obtain ⟨v,r,g,f⟩ := a.ready.next
  rw [Int.add_sub_cancel] at g
  exact ⟨v,r,⟨a.1.next,g⟩,f⟩

theorem Active.result (a : Active x n c h) :
    Key.Open (run x 16) n false ∧ run x 16 (Key.tap n)=(c != h) := by
  obtain ⟨v,r,g,f⟩ := a.last
  have q := g.endAt r f.1
  rw [f.2.2.1,←run_add] at q
  exact q

theorem Route.launch (a : Route x n p e) :
    Strip (run x 7) (Key.tap n) 3 5 ∧
    Active (run x 8) n true (hit p e (x (Key.tap n+13))) := by
  have g := a.1.ready.last
  rw [show place n 3=Key.tap n+2 by unfold place;omega] at g
  obtain ⟨v,w⟩ := capture g a.2
  rw [Int.add_sub_cancel] at v
  rw [show Key.tap n+2-1=Key.tap n+1 by omega,show Key.tap n+2+11=Key.tap n+13 by omega] at w
  exact ⟨v,a.1.next,w⟩

theorem Route.result (a : Route x n p e) :
    Key.Open (run x 24) n false ∧
    run x 24 (Key.tap n)=(!hit p e (x (Key.tap n+13))) := by
  have g := a.launch.2.result
  rw [←run_add] at g
  simpa using g

theorem beginsAt {t : Nat} (a : Key.Open (run x t) n false)
    (m : 26*↑t+50≤3*Key.address n) : Key.begins x := by
  obtain ⟨u,j,g,l⟩ := Key.displacement a
  have f : -11≤Key.correction j := by unfold Key.correction;repeat' first | split | omega
  rw [show Key.correction (Key.index false)=0 by rfl] at l
  refine ⟨Key.phase j+(2-u),?_⟩
  intro i hi
  rw [g.1 i (by omega)]
  congr 1
  omega

theorem routeAt (a : Route x n p e) (m : 24≤n) :
    rings x ↔ hit p e (x (Key.tap n+13))=true := by
  rw [Key.exact (beginsAt a.result.1 (by unfold Key.address Flare.gate;omega)) a.result.1,a.result.2]
  simp

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field.Tap
