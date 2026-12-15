import Rule30.DoubleRelaySerialEdit

/-!
An alternating pair of serial returns. After WV the source writes
01. After V it writes a run of zeros and 11, with the zeros used
up exactly when the next turn starts. Both words recur forever.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate

def Good (d : Data) := (block d true)[d.v.length]?=some false
def pad (d : Data) : Word := List.replicate d.w.length false
def line (d : Data) (b : Bool) : Word :=
  if b then block d true else lastWord d++pad d

def appendant (d : Data) : Nat → Word
  | 0 => d.w
  | 1 => lastWord d
  | i+2 => if i=span d then [false,true]
    else if i=d.v.length then pad d++[true,true] else []

def tag (d : Data) : CTS.Program :=
  ⟨turns d,by unfold turns;omega,fun i => appendant d i.val⟩

def tape (d : Data) (b : Bool) : Nat → Word
  | 0 => [b,true]
  | 1 => true::(if b then d.w else [])
  | i+2 => if b=false ∧ d.v.length<i then (line d b).drop i++[true,true]
    else (block d b).drop i

def mark (d : Data) (b : Bool) : Nat → State
  | 0 => pending b
  | 1 => digit b (some true)
  | i+2 => digit b (line d b)[i]?

def restart (q : State) : State := if q=2 then 1 else if q=4 then 2 else 0
def command (d : Data) (p : Nat) (q : State) : State :=
  if p=0 then choose q else if p=span d+2 then restart q else
    send (line d true)[p-1]? (line d false)[p-1]? q

theorem length (d : Data) (b : Bool) : (line d b).length=span d+1 := by
  cases b
  · simp [line,lastWord,pad,span];omega
  simp [line,size]

theorem get (d : Data) (b : Bool) (i : Nat) (u : i≤span d) :
    ∃ c, (line d b)[i]?=some c :=
  ⟨_,List.getElem?_eq_getElem (by rw [length];omega)⟩

theorem digitAt (d : Data) (b : Bool) (i : Nat) (l : i<(block d b).length) :
    (line d b)[i]?=(block d b)[i]? := by
  cases b
  · change (lastWord d++pad d)[i]?=(lastWord d)[i]?
    exact List.getElem?_append_left l
  rfl

theorem material (d : Data) (b : Bool) (i : Nat) (l : i≤span d) :
    (tape d b (i+2)).head?=(line d b)[i]? := by
  rw [tape]
  split
  · obtain ⟨c,h⟩ := get d b i l
    rw [List.head?_append,List.head?_drop,h]
    rfl
  rename_i a
  rw [List.head?_drop,digitAt]
  rw [size]
  cases b <;> simp at * <;> omega

theorem decoded (d : Data) (b : Bool) (p : Nat) (l : p<turns d) :
    mark d b p≠0 ∧ (tape d b p).head?=some (symbol (mark d b p)) := by
  match p with
  | 0 => cases b <;> simp [mark,tape,pending,symbol]
  | 1 => cases b <;> simp [mark,tape,digit,pending,symbol]
  | i+2 =>
    have u : i≤span d := by unfold turns at l;omega
    obtain ⟨c,h⟩ := get d b i u
    rw [mark,material _ _ _ u,h]
    cases b <;> cases c <;> decide

theorem endWord (d : Data) (b : Bool) :
    tape d b (span d+2)=if b then [true] else [false,true,true] := by
  have e := d.pos
  have u : d.v.length<span d := by unfold span;omega
  cases b
  · rw [tape,if_pos ⟨rfl,u⟩,line,if_neg (by decide)]
    have z : span d=(lastWord d).length+(d.w.length-1) := by
      simp [span,lastWord];omega
    rw [z,List.drop_append,pad,List.drop_replicate,show d.w.length-(d.w.length-1)=1 by omega]
    rfl
  rw [tape,if_neg (fun a => by cases a.1)]
  exact finish d true

theorem last (d : Data) (b : Bool) :
    mark d b (span d+2)=if b then 2 else 4 := by
  rw [mark,←material _ _ _ (Nat.le_refl _),endWord]
  cases b <;> rfl

theorem zero (d : Data) (p : Nat) : command d p 0=0 := by
  simp [command,choose,restart,send]

theorem advanceMark (d : Data) (b : Bool) (p : Nat) (l : p<span d+2) :
    command d p (mark d b p)=mark d b (p+1) := by
  match p with
  | 0 => cases b <;> simp [mark,command,choose,digit,pending]
  | 1 =>
    rw [command,if_neg (by omega),if_neg (by omega),mark,mark,choose_digit]
    cases b <;> rfl
  | i+2 =>
    obtain ⟨c,h⟩ := get d b i (by omega)
    rw [command,if_neg (by omega),if_neg (by omega),mark,h,mark,choose_digit,
      show i+2-1=i+1 by omega]
    cases b <;> rfl

theorem wrap (d : Data) (b : Bool) :
    command d (span d+2) (mark d b (span d+2))=mark d (!b) 0 ∧
      pop (appendant d (span d+2)) (tape d b (span d+2))=tape d (!b) 0 := by
  rw [command,if_neg (by omega),if_pos rfl,last,appendant,if_pos rfl,endWord]
  cases b <;> exact ⟨rfl,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Serial.Alternate
