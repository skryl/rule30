import Rule30.CompassGrowthCounterRacePairTagShiftEchoCarryWave

/-!
The seed contains two independent variable cells and two constants.
The start coordinate uses the input length only. The same background
is all zero on both sides for every length and choice of data.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
namespace Lap
namespace Carry

def blank : Period := ⟨[false],by decide⟩
def install : Encoding where
  left := blank
  right := blank
  start w := -↑w.length-9
  data w := [w[2]?.getD true,false,w[0]?.getD true,true]

def row (n : Nat) (y x : Bool) := install.row (input n y x)
def arrival (n : Nat) := idle n+6
def start (n : Nat) : Int := -↑(arrival n)
def visit (n k : Nat) := idle n+12+18*k
def place (k : Nat) : Int := 6+↑(18*k:Nat)

variable {z : Row} {n i k : Nat} {x y : Bool} {q : Int}

theorem independent (n : Nat) (y x : Bool) :
    install.data (input n y x)=[!x,false,!y,true] ∧
      install.start (input n y x)=start n-3 := by
  refine ⟨rfl,?_⟩
  change -↑(input n y x).length-9=start n-3
  rw [length,start,arrival];omega

theorem field (n : Nat) (y x : Bool) (q : Int) :
    row n y x q=if q=start n then true else if q=start n-1 then !y else
      if q=start n-3 then !x else false := by
  obtain ⟨h,p⟩ := independent n y x
  rw [row,Encoding.row,h,p]
  split
  · rename_i l
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    simp [install,blank,Period.read]
  rename_i l
  dsimp only
  split
  · rename_i d
    change (q-(start n-3)).toNat<4 at d
    rcases show q=start n-3 ∨ q=start n-2 ∨ q=start n-1 ∨ q=start n by omega with
      r|r|r|r
    · simp [r];omega
    · simp [r,show (start n-2-(start n-3)).toNat=1 by omega];omega
    · simp [r,show (start n-1-(start n-3)).toNat=2 by omega];omega
    simp [r,show (start n-(start n-3)).toNat=3 by omega];rfl
  rename_i d
  change ¬(q-(start n-3)).toNat<4 at d
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  simp [install,blank,Period.read]

theorem initial (n : Nat) (y x : Bool) : packet (row n y x) (start n) y x := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i h
    rw [field,if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  all_goals rw [field];repeat' split
  all_goals first | rfl | omega

theorem early (e : packet z (start n) y x) (l : i<arrival n) : signal z 0 i=false := by
  exact Payload.outside (Edge.empty e) _ _ (by unfold start;omega)

theorem stored (e : packet z (start n) y x) :
    packet (run z (idle n)) (-6) y x := by
  have h := e.repeat (9*(n+1))
  rw [show 4*(9*(n+1))=idle n by unfold idle;omega,
    show start n+↑(idle n)= -6 by unfold start arrival;omega] at h
  exact h

theorem tested_packet (e : packet z (start n) y x) :
    packet (run z (arrival n)) 0 y (x ^^ y) := by
  have h := (stored e).six
  rw [←run_add,show (-6:Int)+6=0 by decide] at h
  exact h

theorem returning (e : packet z (start n) y x) (k : Nat) :
    packet (run z (visit n k)) (place k) y (value y x k) := by
  have h := ((stored e).repeat 3).orbit k
  rw [←run_add,←run_add,←Nat.add_assoc,show (-6:Int)+↑(4*3:Nat)=6 by decide] at h
  exact h

theorem waves (n : Nat) (y x : Bool) :
    let z := row n y x
    burst (signal z (start n)) 0 y x ∧ burst (signal z (-6)) (idle n) y x ∧
    burst (signal z 0) (arrival n) y (x ^^ y) ∧
    ∀k,burst (signal z (place k)) (visit n k) y (value y x k) := by
  have e := initial n y x
  exact ⟨e.trace,exposed (stored e),exposed (tested_packet e),fun k => exposed (returning e k)⟩

theorem physical (n : Nat) (y x : Bool) :
    let z := row n y x
    let a := signal z (-6) (idle n+3)
    let b := signal z 0 (arrival n+3)
    let s := source (input n y x) (firstAt n y+a.toNat)
    let t := source (input n y x) (testAt n y+1)
    a=x ∧ b=(a ^^ y) ∧ writes s (T b) ∧
      (CTS.next s).tape[s.tape.tail.length+1]?=some b ∧
      t=after (CTS.next s) (s.tape.tail.length+1) ∧ t.tape.head?=some b ∧
      writes (source (input n y x) (testAt n y+b.toNat)) (if b then [] else U y) := by
  dsimp only
  obtain ⟨_,p,h,_⟩ := waves n y x
  rw [p.2.2.2,h.2.2.2]
  obtain ⟨u,r,q,f⟩ := generated n y x
  exact ⟨rfl,rfl,u,r,q,f,tested n y x⟩

theorem renewal (h : (x ^^ y)=false) (n k : Nat) :
    let z := row n y x
    let a := signal z (place k) (visit n k+3)
    let b := signal z (place (k+1)) (visit n (k+1)+3)
    let s := source (input n y x) (lap n y k+a.toNat)
    let t := source (input n y x) (lap n y (k+1)+1)
    b=(a ^^ y) ∧ writes s (U b) ∧ (CTS.next s).tape[s.tape.tail.length+1]?=some b ∧
      t=after (CTS.next s) (s.tape.tail.length+1) ∧ t.tape.head?=some b := by
  dsimp only
  have p := (waves n y x).2.2.2
  rw [(p k).2.2.2,(p (k+1)).2.2.2,value]
  exact ⟨rfl,lineage h n k⟩

end Carry

end Lap

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
