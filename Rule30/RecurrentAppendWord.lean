import Rule30.RecurrentAppendTrace

/-!
A finite sequence of independently chosen data and padding symbols,
a unique marker, then an unbounded supply of freshly written zero
and padding symbols. The decoder uses exactly two physical cells
per symbol. The seed does not know how many positions will be added.
-/
namespace Rule30.Recurrent.Append

abbrev Pair := Bool × Bool

def predecessor (d : Nat → Pair) : Nat → Bool
  | 0 => false
  | i+1 => (d i).1

def encode (v : Pair) (g c : Bool) : Dual.Command :=
  (v.1 ^^ g ^^ c, v.2 ^^ g ^^ c, c)

def program (m : Nat) (d : Nat → Pair) (c : Nat → Bool) : List Dual.Command :=
  List.ofFn (fun i : Fin m => encode (d i.val) (predecessor d i.val) (c i.val))

theorem encode_ok (v : Pair) (g c : Bool) :
    Dual.write2 (encode v g c) g = v := by
  obtain ⟨a,b⟩ := v
  decide +revert +kernel

theorem programmed (m : Nat) (d : Nat → Pair) (c : Nat → Bool) :
    (program m d c).length = m := by simp [program]

theorem command (m : Nat) (d : Nat → Pair) (c : Nat → Bool) (i : Nat) (lt : i < m) :
    (program m d c)[i]? = some (encode (d i) (predecessor d i) (c i)) := by
  rw [program,List.getElem?_ofFn,dif_pos lt]

theorem running (m : Nat) (d : Nat → Pair) (c : Nat → Bool) (i : Nat) (le : i ≤ m) :
    Dual.control true true (program m d c) i = predecessor d i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Dual.control,command _ _ _ _ (by omega),Dual.act,ih (by omega),encode_ok,predecessor]

theorem arbitrary (m : Nat) (d : Nat → Pair) (c : Nat → Bool) (n i : Nat)
    (lt : i < m) (le : i ≤ n) :
    pair (panel (program m d c) true true n) m i = d i := by
  have h := contents (program m d c) true true n i le (command _ _ _ _ lt)
  rwa [programmed,running _ _ _ _ (by omega),encode_ok] at h

/-- The finite data alphabet. A separate marker is encoded as none. -/
inductive Letter where
  | zero
  | one
  | padding
  deriving DecidableEq

def code : Option Letter → Pair
  | some .zero => (false,true)
  | some .one => (false,false)
  | some .padding => (true,true)
  | Option.none => (true,false)

def decode (v : Pair) : Option Letter :=
  if v.1 then (if v.2 then some .padding else Option.none)
  else if v.2 then some .zero else some .one

theorem decoded (x : Option Letter) : decode (code x) = x := by
  cases x with
  | none => rfl
  | some x => cases x <;> rfl

def symbols (ws : List Letter) (i : Nat) := code ws[i]?
def load (ws : List Letter) (c : Nat → Bool) := program (ws.length+1) (symbols ws) c

def observe (ws : List Letter) (c : Nat → Bool) (n i : Nat) :=
  decode (pair (panel (load ws c) true true n) (ws.length+1) i)

variable (ws : List Letter) (c : Nat → Bool)

theorem size : (load ws c).length = ws.length+1 := programmed _ _ _

theorem final : word (load ws c) true true = true := by
  rw [word,size,load,running _ _ _ _ (Nat.le_refl _),predecessor,symbols,
    List.getElem?_eq_none (Nat.le_refl _)]
  rfl

theorem loaded (n i : Nat) (old : i ≤ ws.length) (le : i ≤ n) :
    observe ws c n i = ws[i]? := by
  rw [observe,load,arbitrary _ _ _ _ _ (by omega) le,symbols,decoded]

theorem allocated (n j : Nat) (le : ws.length+1+2*j ≤ n) :
    observe ws c n (ws.length+1+2*j) = some .zero := by
  have h := data (load ws c) true true n j (by rw [size];exact le)
  rw [size,final] at h
  rw [observe,h]
  rfl

theorem padding (n j : Nat) (le : ws.length+1+2*j+1 ≤ n) :
    observe ws c n (ws.length+1+2*j+1) = some .padding := by
  have h := separator (load ws c) true true n j (by rw [size];exact le)
  rw [size,final] at h
  rw [observe,h]
  rfl

theorem marker (n i : Nat) (le : i ≤ n) :
    observe ws c n i = Option.none ↔ i = ws.length := by
  rcases (show i ≤ ws.length ∨ ws.length < i by omega) with old|new
  · rw [loaded _ _ _ _ old le,List.getElem?_eq_none_iff]
    omega
  · have h : (∃ j, i=ws.length+1+2*j) ∨ (∃ j, i=ws.length+1+2*j+1) := by
      let j := (i-ws.length-1)/2
      by_cases even : i=ws.length+1+2*j
      · exact Or.inl ⟨j,even⟩
      · exact Or.inr ⟨j,by unfold j at *;omega⟩
    rcases h with ⟨j,rfl⟩|⟨j,rfl⟩
    · rw [allocated _ _ _ _ le];simp;omega
    · rw [padding _ _ _ _ le];simp;omega

theorem survives (n i : Nat) (le : i ≤ n) :
    observe ws c (n+1) i = observe ws c n i := by
  have h := retained (load ws c) true true n i le
  rw [size] at h
  rw [observe,observe,h]

end Rule30.Recurrent.Append
