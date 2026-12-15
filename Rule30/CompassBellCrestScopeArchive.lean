import Rule30.CompassBellCrestScopeOrbit

/-!
The initial cap can be found without knowing the input length.
At every smaller possible address all eight sites agree with
the background, regardless of which request bits were copied.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
open Pulse (Word)
open Relay (capAt anchor interval)
open Ribbon (record size)
open Center.Reverse (word)

def atLength (x : Row) (R n : Nat) : Bool :=
  decide (stop n≤R ∧ word x (capAt (n+2)) 8=176)

def archive (x : Row) (n : Nat) : Word :=
  List.ofFn fun i : Fin n => x (capAt (n+2)+8+↑i.val)

def retrieve (x : Row) (R : Nat) : Option Word :=
  ((List.range (R/287+1)).find? (atLength x R)).map (archive x)

variable {w : Word} {x : Row} {R n : Nat}

theorem earlier (l : n<w.length) : word (board w) (capAt (n+2)) 8=144 := by
  have z := geometry w
  have u := (interval (n+2)).2
  have p : capAt (n+2)%143=123 := by omega
  have g := wallBits _ (.inr p)
  rw [if_pos p] at g
  rw [←g]
  apply sameWord
  intro i h
  let j := capAt (n+2)+↑i
  let k := (j-9).toNat/143
  have a := (interval k).1
  change board w j=wall j
  rw [agrees _ _ (by unfold j;omega),Ribbon.board,if_pos (by unfold j;omega),Ribbon.patternAt]
  change Relay.field _ _ (j-anchor k)=wall j
  rw [Relay.field,if_neg (by unfold j;omega),if_neg (by unfold j;omega),Relay.background,wall]
  exact Queue.Flare.same (by omega)

theorem copied (m : Match x (board w) R) (l : stop w.length≤R) :
    archive x w.length=w := by
  have z := geometry w
  apply List.ext_getElem (by simp [archive])
  intro i _ h
  simp only [archive,List.getElem_ofFn]
  change x (record w+↑i)=w[i]
  rw [m _ (by omega) (by omega),agrees _ _ (by omega),Ribbon.original _ _ h]

theorem retrieved (m : Match x (board w) R) :
    retrieve x R=if stop w.length≤R then some w else none := by
  have u := geometry w
  have q (i : Nat) (e : i<w.length) : (!atLength x R i)=true := by
    have v := (interval (i+2)).2
    rw [Bool.not_eq_true',atLength,decide_eq_false_iff_not]
    rintro ⟨l,a⟩
    unfold stop at l
    rw [m.bits (by omega) (by omega),earlier e] at a;contradiction
  rw [retrieve]
  split
  · rename_i l
    have h : (List.range (R/287+1)).find? (atLength x R)=some w.length := by
      rw [List.find?_range_eq_some,atLength,decide_eq_true_eq,List.mem_range]
      refine ⟨⟨l,?_⟩,by unfold stop at l;omega,q⟩
      change word x (capAt (size w)) 8=176
      rw [m.bits (by omega) (by omega),capBits]
    rw [h]
    exact congrArg some (copied m l)
  rename_i l
  have h : (List.range (R/287+1)).find? (atLength x R)=none := by
    rw [List.find?_range_eq_none]
    intro i _
    by_cases e : i<w.length
    · exact q i e
    rw [Bool.not_eq_true',atLength,decide_eq_false_iff_not]
    unfold stop at *
    omega
  rw [h];rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Scope
