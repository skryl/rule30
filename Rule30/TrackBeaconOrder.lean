import Rule30.TrackBeaconLength

/-! Each Script counter has the same frame width. The second marker
shifts the common payload three positions later. In all three
preparations this can only increase its positional value. -/
namespace Rule30.TrackBeacon.Residue.Deck
open DoubleRelay.Bobbin
open Track (Z)
set_option Elab.async false

def Ordered (r : Radix) :=
  ∀b,r.Below (Weave.input [b,false]) (Weave.input [false,b])

theorem order (r : Radix)
    (h : r=marks ∨ r=octal ∨ r=binary) : Ordered r := by
  intro b
  rcases h with rfl|rfl|rfl <;> cases b <;> exact ⟨rfl,by decide +kernel⟩

theorem trans {r : Radix} {a b c : Word} (h : r.Below a b) (g : r.Below b c) :
    r.Below a c := ⟨h.size.trans g.size,Nat.le_trans h.ord g.ord⟩

theorem around {r : Radix} {a b : Word} (h : r.Below (Weave.input a) (Weave.input b))
    (u v : Word) : r.Below (Weave.input (u++a++v)) (Weave.input (u++b++v)) := by
  simp only [Weave.input,List.flatMap_append]
  exact ((Radix.Below.id r _).join h).join (Radix.Below.id ..)

theorem slide {r : Radix} (h : Ordered r) (P : Word) :
    r.Below (Weave.input (P++[false])) (Weave.input (false::P)) := by
  induction P with
  | nil => exact Radix.Below.id ..
  | cons b u ih =>
    have a := around ih [b] []
    have c := around (h b) [] u
    simp only [List.nil_append,List.cons_append,List.append_nil] at a c ⊢
    exact trans a c

theorem move {r : Radix} (h : Ordered r) (P : Word) (n : Nat) :
    r.Below (Weave.input (P++Z n)) (Weave.input (Z n++P)) := by
  induction n with
  | zero => simp [Z]; exact Radix.Below.id ..
  | succ n ih =>
    have a := around ih [] [false]
    have b := around (slide h P) (Z n) []
    rw [Track.Z_add,show Z 1=[false] from rfl]
    simp only [List.append_assoc,List.cons_append,List.nil_append,List.append_nil] at a b ⊢
    exact trans a b

theorem below {r : Radix} (h : Ordered r) : r.Below X Y := by
  have x : X=Weave.input (Track.frame Script.payload 7 (16*Script.alphabet.B)) := rfl
  have y : Y=Weave.input (Track.frame Script.payload 10 (16*Script.alphabet.B)) := rfl
  have e : 16*Script.alphabet.B-7=3+(16*Script.alphabet.B-10) := by rw [Script.base]
  have a := around (move h Script.payload 3) (Z 7) (Z (16*Script.alphabet.B-10))
  rw [x,y,Track.frame,Track.frame,e,Track.Z_add,show 10=7+3 from rfl,Track.Z_add 7 3]
  simpa only [List.append_assoc] using a

end Rule30.TrackBeacon.Residue.Deck
