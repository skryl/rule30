import Rule30.DoubleTapePentRadixPairCompare
import Rule30.DoubleTapePentRadixPairEdit

/-! A single quiet orbit sensitive to either write. At every fourth
turn both digits are admitted high. Suppressing the first, second
or both gives different alarm schedules. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Pair.Cycle

def data : Stream := fun k => [(false,true),(true,false),(true,true),(false,false)][k%4]!
def Live (x : Row) := Ready x data 0 6
def point (k : Nat) : Value := [6,7,1,0][k%4]!

theorem same (k r : Nat) : data (4*k+r)=data r := by
  rw [data,data,show (4*k+r)%4=r%4 by omega]

theorem full (k : Nat) : value data 0 6 k=point k := by
  have e : ∀j : Fin 4,advance (data j.val) (point j.val)=point (j.val+1) := by decide +kernel
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [value_succ,Nat.zero_add,ih]
    have h := e ⟨k%4,by omega⟩
    simp only [point,data,Nat.mod_mod,show ((k%4)+1)%4=(k+1)%4 by omega] at h
    exact h

abbrev Index := Fin 5
def position (r : Nat) : Index := ⟨if r=0 then 0 else 1+(r-1)%4,by split <;> omega⟩
def step (r : Index) : Index := ⟨if r.val=4 then 1 else r.val+1,by split <;> omega⟩
def saved (a b : Bool) (j : Index) : Value :=
  [[4,6,5,1,2],[5,3,2,4,5],[6,4,7,3,0],[7,1,0,6,7]][2*a.toNat+b.toNat]![j.val]!
def due (a b : Bool) (r : Nat) :=
  if a then b=false ∧ r%4=1 else if b then r%4=3 else r=0

theorem position_succ (r : Nat) : position (r+1)=step (position r) := by
  apply Fin.ext
  simp only [position,step]
  split <;> split <;> split <;> omega

theorem nextData (k r : Nat) : data (4*k+1+r)=data (1+(position r).val) := by
  simp only [data,position]
  split <;> congr 1 <;> omega

theorem path (k r : Nat) (a b : Bool) :
    value data (4*k+1) (bits false a b) r=saved a b (position r) := by
  induction r with
  | zero =>
    rw [value_zero]
    exact (by decide : ∀u v : Bool,bits false u v=saved u v (position 0)) _ _
  | succ r ih =>
    rw [value_succ,ih,nextData,position_succ]
    exact (by decide : ∀u v : Bool,∀j : Index,
      advance (data (1+j.val)) (saved u v j)=saved u v (step j)) _ _ _

theorem reportsAt (k r : Nat) (a b : Bool) :
    value data (4*k+1) (bits false a b) r=4 ↔ due a b r := by
  have e : ∀u v : Bool,∀j : Index,saved u v j=4 ↔
      if u then v=false ∧ j.val=1 else if v then j.val=3 else j.val=0 := by decide +kernel
  rw [path,e]
  cases a <;> cases b <;> simp [due,position] <;> split <;> omega

variable {x : Row}

theorem Live.quiet (g : Live x) : Date.quiet x := by
  have h (k : Nat) : value data 0 6 k≠4 := by
    rw [full]
    exact (by decide : ∀j : Fin 4,([6,7,1,0] : List Value)[j.val]!≠4) ⟨k%4,by omega⟩
  intro t
  rw [(Ready.report g _).1,(Ready.report g _).2]
  exact ⟨fun ⟨k,_,e⟩ => h k e,fun ⟨k,_,e⟩ => h k e⟩

theorem Live.ready (g : Live x) (k : Nat) : Ready (orbit x (4*k)) data (4*k) 6 := by
  have h := Ready.after g (4*k)
  rw [Nat.zero_add,full,point,show 4*k%4=0 by omega] at h
  exact h

theorem Live.writes (g : Live x) (k : Nat) :
    let z := orbit x (4*k)
    run z 65778 1742=true ∧ run z 68430 518=true ∧
    InputScan (run z period) data (4*k+1) false true true := by
  have h := g.ready k
  have a := h.round.outA.bit
  have b := h.round.outB.bit
  have e : data (4*k)=data 0 := same k 0
  rw [e] at a b
  have u := h.relay
  rw [h.round.scan.three.bit,a,b] at u
  exact ⟨a,b,u⟩

end Rule30.HiddenTile.Holly.Home.Radix.Pair.Cycle
