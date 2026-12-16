import Rule30.DoubleRelayBobbinScriptSource

/-! Exact length of the fixed table. Whenever a controller cell emits
two letters they are both unflagged at the next step and have width 16B.
An increment of X gives a witness for equality. -/
namespace Rule30.DoubleRelay.Bobbin.Script
open Track (Lane Sym parts signal mark)
set_option Elab.async false

private def paired (x : Deck.Cell PC) (b : Bool) : Bool :=
  match machine.output b x with
  | [y,z] => !machine.flag y && !machine.flag z &&
      decide (machine.kind y≠.halt) && decide (machine.kind z≠.halt)
  | _ => true

private def tests (x : Deck.Cell PC) := paired x false && paired x true

private theorem checked : alphabet.all.all tests=true := by decide +kernel

private theorem quiet {x y z : Deck.Cell PC} {b : Bool}
    (h : machine.output b x=[y,z]) (d : Bool) :
    Track.width machine alphabet.B (.cell d y)=16*alphabet.B ∧
    Track.width machine alphabet.B (.cell false z)=16*alphabet.B := by
  have e := List.all_eq_true.mp checked x (alphabet.complete x)
  have q : paired x b = true := by
    rw [tests,Bool.and_eq_true] at e
    cases b
    · exact e.1
    exact e.2
  simp [paired,h] at q
  obtain ⟨⟨⟨a,c⟩,l⟩,r⟩ := q
  constructor
  · cases j : machine.kind y <;> simp [Track.width,j,a] <;> contradiction
  cases j : machine.kind z <;> simp [Track.width,j,c] <;> contradiction


private theorem pairedCost (d : Bool) (l : Lane) {x y z : Deck.Cell PC}
    (h : machine.output (signal machine l x) x=[y,z]) :
    alphabet.demand machine (l,.cell d x)=48*alphabet.B+3 := by
  obtain ⟨u,v⟩ := quiet h d
  simp only [Track.Alphabet.demand,Track.Alphabet.left,Track.Alphabet.right,parts,h,mark,
    List.map_cons,List.map_nil,Track.Alphabet.tape,List.flatMap_cons,List.flatMap_nil,
    List.length_append,Track.Alphabet.block_length,List.length_cons,List.length_nil,u,v]
  rw [Track.width]
  omega

theorem demand (l : Lane) (s : Sym (Deck.Cell PC)) :
    alphabet.demand machine (l,s)≤48*alphabet.B+3 := by
  cases s with
  | cell d x =>
    cases e : machine.output (signal machine l x) x with
    | nil =>
      simp only [Track.Alphabet.demand,Track.Alphabet.left,Track.Alphabet.right,parts,e,
        Track.Alphabet.tape,List.flatMap_singleton,Track.Alphabet.block_length,
        List.length_cons,List.length_nil,Track.width]
      omega
    | cons y ys =>
      cases ys with
      | nil =>
        have h := Track.width_hi machine alphabet.B (.cell d y)
        simp only [Track.Alphabet.demand,Track.Alphabet.left,Track.Alphabet.right,parts,e,
          mark,List.map_nil,Track.Alphabet.tape,List.flatMap_singleton,
          Track.Alphabet.block_length,List.length_cons,List.length_nil]
        rw [Track.width]
        omega
      | cons z zs =>
        have two : (machine.output (signal machine l x) x).length≤2 :=
          Deck.small program x _
        rw [e,List.length_cons,List.length_cons] at two
        have empty : zs=[] := List.length_eq_zero_iff.mp (by omega)
        subst zs
        exact Nat.le_of_eq (pairedCost d l e)
  | _ =>
    simp only [Track.Alphabet.demand,Track.Alphabet.left,Track.Alphabet.right,parts,
      Track.Alphabet.tape,List.flatMap_singleton,Track.Alphabet.block_length,
      List.length_cons,List.length_nil,Track.width]
    omega

private theorem fold {n : Nat} (g : 1≤n) {xs : List Nat} (h : ∀x∈xs,x≤n) :
    xs.foldr max 1≤n := by
  induction xs with
  | nil => exact g
  | cons x xs ih =>
    rw [List.foldr_cons,Nat.max_le]
    exact ⟨h x (.head _),ih (fun y u => h y (.tail _ u))⟩

theorem capacity : alphabet.capacity machine=48*alphabet.B+3 := by
  apply Nat.le_antisymm
  · apply fold (by omega)
    intro n e
    obtain ⟨⟨l,x⟩,_,rfl⟩ := List.mem_map.mp e
    exact demand l x
  let x : Deck.Cell PC := .plain .upX (.reg (some .X))
  let y : Deck.Cell PC := .plain .target (.reg (some .X))
  have g : machine.output (signal machine .even x) x=[y,y] := rfl
  have a : (Lane.even,Sym.cell true x) ∈ alphabet.slots machine :=
    (alphabet.mem_slots machine _ _).mpr rfl
  rw [←pairedCost true .even g]
  exact Track.Alphabet.fold_high (List.mem_map.mpr ⟨_,a,rfl⟩)

theorem payloadExact : payload.length=12885098496 := by
  rw [payload,Track.Alphabet.program_length,Track.Alphabet.size,capacity,base]

theorem totalExact : ((List.ofFn source.rules).map List.length).sum=103080788024 := by
  rw [rules,Track.Shape.total,payloadExact]

end Rule30.DoubleRelay.Bobbin.Script
