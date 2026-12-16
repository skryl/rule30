import Rule30.FlareTidepoolCone

/-! A literal three-input NOR at time 41. Only the first forty
raw eastern sites are used, including the three independent bits
at offsets 0, 5 and 10. The entire farther suffix is arbitrary. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
open Center (word_bit)
open Center.Reverse (short crop)
open Center.Reverse renaming word → wrd
set_option Elab.async false
variable {x y : Row} {a i : Int} {b : Bool} {t u n m k : Nat}

abbrev Word := List Bool

def record (a : Bool) : Word := [a,false,false,false,false]

def header (a b c : Bool) : Word :=
  record a ++ record b ++ record c ++ List.replicate 25 false

def word (a b c : Bool) := a.toNat+32*b.toNat+1024*c.toNat

def raw (w : Word) : Row := fun i => if i<0 then false else w.getD i.toNat false

def nor (a b c : Bool) := !(a || b || c)

theorem open41 : Opens 41 := by unfold Opens;decide

theorem bits (a b c : Bool) (tail : Word) :
    Matches (raw (header a b c++tail)) 40 (word a b c) := by
  have d : ∀a b c : Bool,∀i : Fin 40,
      (header a b c).getD i.val false=(word a b c).testBit i.val := by decide +kernel
  intro i h
  rw [raw,if_neg (by omega),show (i:Int).toNat=i by omega]
  have z : i<(header a b c).length := by
    simpa [header,record] using h
  simp only [List.getD,List.getElem?_append_left z]
  exact d a b c ⟨i,h⟩

theorem logic (a b c : Bool) :
    (packed (word a b c <<< 2) 41).testBit 0=nor a b c := by
  decide +revert +kernel

theorem evaluate (a b c : Bool) (tail : Word) :
    sample (raw (header a b c++tail)) 41=nor a b c :=
  (execute (bits a b c tail) (Nat.le_refl 41)).trans (logic a b c)

theorem alarm (a b c : Bool) (tail : Word) :
    Column.detects (install 41 (raw (header a b c++tail))) ↔ a=false ∧ b=false ∧ c=false := by
  rw [detects _ open41,evaluate,nor]
  simp [and_assoc]

theorem level (a b c : Bool) (tail : Word) :
    run (install 41 (raw (header a b c++tail))) (Pin.due 41) 2=(a || b || c) := by
  rw [read _ open41,evaluate,nor,Bool.not_not]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool
