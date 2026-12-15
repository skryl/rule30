import Rule30.WatchHeadCycleRun

/-!
At every one of infinitely many pairs of launches on tape 10, the
actual calibrated band decodes as 10 and then 010. The marked slot
is tested on zero at every odd launch. The wall is always quiet.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Cycle

def even (i : Nat) := 2^(6*i)*39-39
def odd (i : Nat) := 2^(6*i)*2472-39

private theorem ages (i : Nat) :
    (boardOf .iz).E+even i=launch (6*i) [true,false] ∧
    (boardOf .iz).E+odd i=launch (6*i+3) [false,true,false] := by
  have h := Nat.two_pow_pos (6*i)
  rw [formula,formula,Nat.pow_add]
  change 39+(2^(6*i)*39-39)=2^(6*i)*39 ∧
    39+(2^(6*i)*2472-39)=2^(6*i)*8*309
  omega

theorem times (i : Nat) : even i<odd i ∧ odd i<even (i+1) := by
  unfold even odd
  rw [Nat.mul_succ 6 i,Nat.pow_add]
  have h := Nat.two_pow_pos (6*i)
  omega

theorem words (i : Nat) :
    let c := boardOf .iz
    c.parse (c.row (even i)) (6*i) [true,false]=true ∧
    c.parse (c.row (odd i)) (6*i+3) [false,true,false]=true ∧
    ¬c.Mark 2 1 (c.row (odd i)) := by
  intro c
  obtain ⟨a,b⟩ := ages i
  refine ⟨(c.parsed a ..).mpr ⟨rfl,rfl⟩,(c.parsed b ..).mpr ⟨rfl,rfl⟩,?_⟩
  rintro ⟨j,w,_,x⟩
  have e := ((c.parsed b ..).mp x).2
  exact Bool.noConfusion (List.cons.inj e).1

theorem moves (i : Nat) :
    Move .iz (even i) (odd i-even i) ∧ Move .iz (odd i) (even (i+1)-odd i) := by
  obtain ⟨a,b⟩ := ages i
  rw [observed .iz a,observed .iz b]
  have p : (phase prog (6*i)).val=0 := by change (6*i)/3%2=0;omega
  have l := crossed prog (6*i) true [false]
  have r := crossed prog (6*i+3) false [true,false]
  rw [show production prog (6*i) true=[true,false] from
    congrArg prog.rules (show phase prog (6*i)=⟨0,by decide⟩ from Fin.ext p)] at l
  rw [show production prog (6*i+3) false=[] from rfl,
    show 6*i+3+3=6*(i+1) by omega] at r
  have h := (ages (i+1)).1
  rw [←a,show [false]++[true,false]=[false,true,false] by rfl,←b] at l
  rw [←b,List.append_nil,←h] at r
  omega

theorem perpetual :
    ¬Watched.alarm.eventually (encode.row [true,false]) ∧
    ∀ n, ¬goal.marked (source [true,false] n) ∧ ¬CTS.halted (source [true,false] n) := by
  rw [prepared]
  exact ⟨safe (k:=.iz) rfl,unmarked⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Cycle
