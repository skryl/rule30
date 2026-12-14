import Rule30.QuickLogic

/-!
Three stationary sites give an exact comparison readout at the seventh
tick of every pass. At a different position three sites also suffice to
read the clocked sum of inputs at every pass.
-/
namespace Rule30.Quick

def gate (b : Bool) : Detector := ⟨0,[false,false,b],by simp⟩
def alarm := gate false
def sum : Detector := ⟨-1,[true,true,true],by decide⟩
def mark (x : Nat) := enable x && operand x
def done (x : Nat) : Prop := mark x=true

theorem gate_iff (b : Bool) (x : Row) :
    (gate b).fires x ↔ x 0=false ∧ x 1=false ∧ x 2=b := by
  constructor
  · intro h
    exact ⟨h ⟨0,by simp [gate]⟩,h ⟨1,by simp [gate]⟩,h ⟨2,by simp [gate]⟩⟩
  rintro ⟨a,u,v⟩ ⟨i,hi⟩
  change i<3 at hi
  match i with
  | 0 => exact a
  | 1 => exact u
  | 2 => exact v
  | _+3 => omega

theorem sum_iff (x : Row) :
    sum.fires x ↔ x (-1)=true ∧ x 0=true ∧ x 1=true := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩⟩
  rintro ⟨a,u,v⟩ ⟨i,hi⟩
  change i<3 at hi
  match i with
  | 0 => exact a
  | 1 => exact u
  | 2 => exact v
  | _+3 => omega

variable {x : Nat}

theorem Ready.gates (h : Ready x) (b : Bool) (n d : Nat) (hd : d<8) :
    (gate b).fires (run (row x) (8*n+d)) ↔ d=7 ∧ enable (word x (n+1))=b := by
  rw [gate_iff,h.phase n d (by omega),center,edge,show (2:Int)=1+↑(1:Nat) by decide,
    right,clock,Nat.mod_eq_of_lt hd]
  by_cases e : d=7
  · rw [e,(h.stable n).at7.1,(h.stable n).at7.2,word]
    simp
  simp [e]

theorem Ready.sums (h : Ready x) (n d : Nat) (hd : d<8) :
    sum.fires (run (row x) (8*n+d)) ↔
      d=6 ∧ (enable (word x n) && (augend (word x n) ^^ addend (word x n)))=true := by
  rw [sum_iff,h.phase n d (by omega),left _ _ (by decide),center,edge]
  have e : wall d (-(-1:Int)).toNat=true ∧ clock d=true ↔ d=6 :=
    (show ∀ u : Fin 8, wall u.val 1=true ∧ clock u.val=true ↔ u.val=6 by decide) ⟨d,hd⟩
  rw [←and_assoc,e]
  exact and_congr_right (by intro a;rw [a,(h.stable n).logic.2.2.2.1])

theorem Ready.readout (h : Ready x) (t : Nat) :
    alarm.fires (run (row x) t) ↔ t%8=7 ∧ done (word x (t/8)) := by
  have e := h.gates false (t/8) (t%8) (by omega)
  rw [show 8*(t/8)+t%8=t by omega,word,(h.stable _).update] at e
  simpa only [done,mark,nand,Bool.not_eq_false'] using e

theorem Ready.reports (h : Ready x) (t : Nat) :
    alarm.fires (run (row x) t) ↔ ∃ n, t=8*n+7 ∧ done (word x n) := by
  rw [h.readout]
  constructor
  · rintro ⟨u,v⟩
    exact ⟨_,by omega,v⟩
  rintro ⟨n,e,u⟩
  rw [show t/8=n by omega]
  exact ⟨by omega,u⟩

def machine : Simulation next done alarm where
  Rel x y := Ready x ∧ y=row x
  finish := by
    rintro x _ ⟨h,rfl⟩ e
    exact ⟨7,(h.readout 7).mpr ⟨rfl,e⟩⟩
  advance := by
    rintro x _ ⟨h,rfl⟩ ne
    refine ⟨8,by decide,⟨h.next,h.pass⟩,?_⟩
    intro j hj f
    have e := (h.readout j).mp f
    rw [show j/8=0 by omega] at e
    exact ne e.2

theorem Ready.correct (h : Ready x) :
    Halts Quick.next done x ↔ alarm.eventually (row x) := machine.correct ⟨h,rfl⟩

theorem Ready.cascade (h : Ready x) (n : Nat) :
    let y := run (row x) (8*n)
    let z := run (row x) (8*(n+1))
    z 1=nand (y 1) (!y 3 && !y 4 && y 5) ∧ z 2=z 1 := by
  rw [h.round n,h.round (n+1),word]
  exact ⟨(h.stable n).update,(h.stable n).next.1⟩

theorem Ready.separation (h : Ready x) {t : Nat} (a : alarm.fires (run (row x) t)) :
    ¬alarm.fires (run (row x) (t+8)) := by
  obtain ⟨n,rfl,z⟩ := (h.reports _).mp a
  rw [show 8*n+7+8=8*(n+1)+7 by omega,alarm,
    h.gates false (n+1) 7 (by decide),word,word,
    (h.stable n).next.update,(h.stable n).update]
  change (enable (word x n) && operand (word x n))=true at z
  simp [nand,z]

end Rule30.Quick
