import Rule30.PentaTollEastStrikeGridFifoSerialEdge

/-! Any two distinct codewords of the same length leave a detectable
moving boundary where the last high letter meets a long zero run.
The offset within the last high depends only on the two codewords. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Edge
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 740

def copies (v : Word) : Nat → Word
  | 0 => []
  | n+1 => v++copies v n

theorem size (v : Word) (n : Nat) : (copies v n).length=n*v.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.succ_mul,Nat.add_comm]

theorem append (v : Word) (n : Nat) : copies v (n+1)=copies v n++v := by
  induction n with
  | zero => simp [copies]
  | succ n ih => exact (congrArg (List.append v) ih).trans (List.append_assoc ..).symm

theorem prefixBits {x : Row} {a : Int} {u v : Word}
    (h : Window.Slice x a (u++v)) (j : Nat) (l : j<u.length) :
    some (x (a+j))=u[j]? := by
  rw [h j (by rw [List.length_append];omega),List.getElem_append_left l,List.getElem?_eq_getElem l]

theorem suffixBits {x : Row} {a : Int} {u v : Word}
    (h : Window.Slice x a (u++v)) (j : Nat) (l : j<v.length) :
    some (x (a+j+u.length))=v[j]? := by
  rw [show a+j+u.length=a+↑(u.length+j:Nat) by omega,
    h _ (by rw [List.length_append];omega),List.getElem_append_right (by omega),
    List.getElem?_eq_getElem l]
  simp only [Nat.add_sub_cancel_left]

theorem translated {x : Row} {a : Int} {u v : Word} {n : Nat}
    (h : Window.Slice x a (u++copies v (n+1))) (e : u.length=v.length) (j : Nat)
    (l : j<u.length+n*u.length) :
    x (a+j)=x (a+j+u.length) ↔ (u++copies v n)[j]?=(v++copies v n)[j]? := by
  have b := h
  rw [append] at b
  rw [←List.append_assoc] at b
  have q := prefixBits b j (by rw [List.length_append,size,←e];exact l)
  rw [copies] at h
  have r := suffixBits h j (by rw [List.length_append,size,←e];exact l)
  rw [←q,←r,Option.some.injEq]

theorem boundary {x : Row} {a : Int} {u v : Word} {n i : Nat}
    (h : Window.Slice x a (u++copies v (n+1))) (e : u.length=v.length)
    (l : i<u.length) (d : u[i]?≠v[i]?) (s : ∀j,i<j → u[j]?=v[j]?) :
    Boundary x (a+i) u.length (n*u.length) := by
  constructor
  · intro z
    have t := (translated h e i (by omega)).mp z
    rw [List.getElem?_append_left l,List.getElem?_append_left (e ▸ l)] at t
    exact d t
  intro j f g
  let k := (j-a).toNat
  have u1 : i<k := by unfold k;omega
  have u2 : k<u.length+n*u.length := by unfold k;omega
  rw [show j=a+k by unfold k;omega]
  apply (translated h e k u2).mpr
  by_cases m : k<u.length
  · rw [List.getElem?_append_left m,List.getElem?_append_left (e ▸ m),s k u1]
  rw [List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),e]

theorem displacement {x : Row} {a b : Int} {u v : Word} {n t : Nat}
    (e : u.length=v.length) (d : u≠v)
    (old : Window.Slice x a (u++copies v (n+1)))
    (new : Window.Slice (run x t) b (u++copies v (n+1)))
    (l : 2*t≤n*u.length) (p : b+t≤a+↑(n*u.length)) (q : a+t≤b+↑(n*u.length)) :
    b=a+t := by
  obtain ⟨i,r,z,s⟩ := lastDiff e d
  have h := slope (boundary old e r z s) (boundary new e r z s) l (by omega) (by omega)
  omega

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Serial.Edge
