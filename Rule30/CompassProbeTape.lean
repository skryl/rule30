import Rule30.CompassProbeClock

/-!
A fixed finite input code. Each step keeps the right header, updates
a tape of arbitrary length and advances the far period by one site.
Every old prefix has a bounded inverse using just that prefix.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Probe
open Ruler
open Arithmetic (Tape Agree iterate)
open Odometer (blank)

def input (w : List Bool) : Tape := fun i => w[i]?.getD false

def left : Period := ⟨List.ofFn fun i : Fin 5 => label i.val,by rw [List.length_ofFn];decide⟩

theorem left.bit (k : Nat) : left.read k=label k := by
  simp only [left,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
  rw [label,label,rail,rail,show loc (k%5)%5=loc k%5 by unfold loc;omega]

def anchor (w : List Bool) : Int := -13-5*w.length

def patch (w : List Bool) :=
  List.ofFn fun i : Fin (13+5*w.length) => put (input w) (anchor w+i.val)

def code : Encoding where
  left := Probe.left
  right := Watched.code.right
  start := anchor
  data := patch

theorem free (w : List Bool) (d : Nat) (h : w.length≤d) :
    put (input w) (loc d)=rail (loc d) := by
  rw [put.at,input,List.getElem?_eq_none h]
  simp

theorem encoded (w : List Bool) : code.row w=put (input w) := by
  funext j
  rw [Encoding.row]
  change (if j<anchor w then left.read (anchor w-j-1).toNat else
    let k := (j-anchor w).toNat
    if h : k<(patch w).length then (patch w).get ⟨k,h⟩
    else Watched.code.right.read (k-(patch w).length))=_
  split
  · rw [left.bit]
    obtain ⟨d,rfl⟩ : ∃ d : Nat, j=loc d :=
      ⟨(-14-j).toNat,by unfold anchor at *;unfold loc;omega⟩
    rw [free _ _ (by unfold anchor loc at *;omega),label,rail,rail,
      show loc (anchor w-loc d-1).toNat%5=loc d%5 by unfold anchor loc at *;omega]
  dsimp only
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn]
    rw [show anchor w+↑(j-anchor w).toNat=j by omega]
  rename_i h
  simp only [patch,List.length_ofFn,anchor] at h
  have a : 0≤j := by unfold anchor at *;omega
  rw [put.ready _ _ (by omega),seed,if_neg (by omega)]
  simp [Watched.code,Period.read]

theorem base : code.row []=seed := by
  rw [encoded,show input []=blank by funext i;simp [input,blank],put.blank]

theorem simulates (w : List Bool) (n : Nat) :
    launch (code.row w) n=put (iterate step n (input w)) := by
  rw [encoded,launch,orbit]

theorem fetched (w : List Bool) (n : Nat) :
    mask (launch (code.row w) n)=iterate step n (input w) := by
  rw [simulates,mask.put]

theorem backing (w : List Bool) (n d : Nat) (h : w.length+64*n≤d) :
    launch (code.row w) n (loc d)=rail (loc d+n) := by
  rw [launch,encoded,show rail (loc d+n)=rail (loc d+3*↑(32*n:Nat)) by
    rw [rail,rail,show (loc d+↑n)%5=(loc d+3*↑(32*n:Nat))%5 by omega],← rail.after]
  apply cone
  intro j _ hi
  obtain ⟨k,rfl⟩ : ∃ k : Nat, j=loc k :=
    ⟨(-14-j).toNat,by unfold loc at *;omega⟩
  exact free _ _ (by unfold loc at *;omega)

def undo (n w : Nat) := iterate step (2^w*(n+1)-n)

theorem previous (u : Tape) (n w : Nat) : Agree w (undo n w (iterate step n u)) u := by
  have a : n+1≤2^w*(n+1) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  rw [undo,← Arithmetic.iterate_add,Nat.add_sub_of_le (by omega)]
  exact (view.law 32).repeats w (n+1) u

theorem recover (w : List Bool) (n k : Nat) :
    Agree k (undo n k (mask (launch (code.row w) n))) (input w) := by
  rw [fetched]
  exact previous _ _ _

/-- Generate any initial tape having a fixed finite support bound. -/
def word (u : Tape) (n : Nat) := List.ofFn fun i : Fin n => u i.val

theorem word.put {u : Tape} {n : Nat} (h : ∀ i≥n, u i=false) :
    code.row (word u n)=Probe.put u := by
  rw [encoded]
  apply congrArg Probe.put
  funext i
  by_cases k : i<n
  · rw [input,List.getElem?_eq_getElem (by simp only [word,List.length_ofFn];exact k)]
    simp [word]
  rw [input,List.getElem?_eq_none (by simp only [word,List.length_ofFn];omega),h _ (by omega)]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Probe
