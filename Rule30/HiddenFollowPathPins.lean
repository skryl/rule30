import Rule30.HiddenFollowPathFinite

/-!
Literal sites for the two stored operands and for each candidate
payload. The sites and polarity depend on array coordinates alone.
The high cost of a selected record is spent moving through this
fixed layout. It is never reflected in an initial position.
-/
namespace Rule30.HiddenFollow.Phase.Path
open HiddenTile
open Pair (Bits)

variable {x : Row} {j : Int} {p m k n : Nat} {a b : Bool} {u : List Bool}

theorem pin (h : Cold x j p (a::(!a)::u)) :
    x (j-360)=(a ^^ bias p) := by
  have z := h.slot.1 1671 (by decide)
  rwa [bit,show j-2031+↑(1671:Nat)=j-360 by omega] at z

theorem complement (h : Cold x j p ((!a)::a::u)) :
    x (j-360)=(!a ^^ bias p) := by
  apply pin
  simpa using h

theorem pair (h : Cold x j p (a::(!a)::true::(!b)::b::u)) :
    x (j-360)=(a ^^ bias p) ∧ x (j-3585)=(!b ^^ bias (p+39)) := by
  have z := complement h.slot.2.2
  rw [show span true=1194 by rfl,show j-2031-↑(1194:Nat)-360=j-3585 by omega] at z
  exact ⟨pin h,z⟩

theorem first_term (a b : Bool) :
    let v := repeatWord (term true a b) 59 ++ aligner true
    distance v=411738 ∧ v.length=416 := by
  obtain ⟨w,l,g,_⟩ := costs true a b
  obtain ⟨d,q,_⟩ := repeated _ g 59
  dsimp only
  rw [distance_append,List.length_append,d,w,q,l]
  decide

theorem operands {v : List (Bool × Bool)} (h : Cold x j p (side true v)) (l : k<v.length) :
    let r := j-411738*↑k
    let t := p+5408*k
    x (r-360)=(v[k].1 ^^ bias t) ∧ x (r-3585)=(!v[k].2 ^^ bias (t+39)) := by
  induction v generalizing j k p with
  | nil => simp at l
  | cons z v ih =>
    obtain ⟨a,b⟩ := z
    rw [side] at h
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero,Nat.add_zero]
      exact pair h
    | succ k =>
      rw [←List.append_assoc] at h
      have w := h.skip
      rw [(first_term a b).1,(first_term a b).2] at w
      rw [List.length_cons] at l
      simp only [List.getElem_cons_succ]
      have e := ih w (k:=k) (by omega)
      dsimp only at e ⊢
      rwa [show j-↑(411738:Nat)-411738*↑k=j-411738*↑(k+1:Nat) by omega,
        show p+13*416+5408*k=p+5408*(k+1) by omega] at e

theorem payload {v : List Bool} (h : Cold x j p (bank v)) (l : k<v.length) :
    x (j-8124*↑k-360)=(!v[k] ^^ bias (p+104*k)) := by
  induction v generalizing j k p with
  | nil => simp at l
  | cons d v ih =>
    rw [bank] at h
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero,Int.natCast_zero,Int.mul_zero,Int.sub_zero,Nat.mul_zero,Nat.add_zero]
      exact complement h
    | succ k =>
      have w := h.skip
      rw [(one_cell d).1,(one_cell d).2.1] at w
      rw [List.length_cons] at l
      have e := ih w (k:=k) (by omega)
      rw [List.getElem_cons_succ]
      rwa [show j-↑(8124:Nat)-8124*↑k=j-8124*↑(k+1:Nat) by omega,
        show p+13*8+104*k=p+104*(k+1) by omega] at e

theorem stored (r : Rows m) (l : k<n) (f g : Bits) :
    let x := Finite.row r n f g
    let y := origin m k
    let p := phase m k
    (∀i,∀h : i<(r k).inputs.length,
      x (y-411738*↑i-360)=((r k).inputs[i].1 ^^ bias (p+5408*i)) ∧
      x (y-411738*↑i-3585)=(!(r k).inputs[i].2 ^^ bias (p+5408*i+39))) ∧
    (∀i,∀h : i<(r k).cells.length,
      x (y-411738*↑m-8124*↑i-360)=(!(r k).cells[i] ^^ bias (p+5408*m+104*i))) := by
  have h := Finite.sub (f:=f) (g:=g) r l
  rw [program] at h
  have w := h.skip
  rw [(balanced r k).1,(balanced r k).2.1,Int.zero_sub,Block.body] at w
  have c := take (take w)
  have z := c.skip
  obtain ⟨d,t,_⟩ := amount true (r k).inputs
  rw [d,t,if_pos rfl,if_pos rfl,(r k).rows,show (↑(411738*m:Nat):Int)=411738*↑m by omega,
    show 13*(416*m)=5408*m by omega] at z
  exact ⟨fun i e => operands (take c) e,fun i e => payload z e⟩

theorem gates (r : Rows m) (l : k<n) (f g : Bits) (i : Nat) (h : i<390) :
    Finite.row r n f g (764+390*↑(slot m k)+↑i)=
      (((Pair.cell false false).testBit i ^^ (f k && Pair.dataMask.testBit i)) ^^
        (g k && Pair.queryMask.testBit i)) ∧
    ¬(Pair.dataMask.testBit i && Pair.queryMask.testBit i)=true := by
  have w := (Pair.installed (expand m (Finite.zero n f)) (expand m (Finite.zero n g))
    (fun _ => false)).2 (slot m k) i h
  rw [fetch,fetch,Finite.zero,Finite.zero,if_pos l,if_pos l] at w
  rw [Finite.row,Pair.Converter.install,if_neg (by omega),if_neg (by omega),
    show (764:Int)+390*↑(slot m k)+↑i-(0+748)=Pair.home (slot m k)+↑i by unfold Pair.home;omega,
    w,Pair.separate]
  exact ⟨rfl,Pair.pins i⟩

end Rule30.HiddenFollow.Phase.Path
