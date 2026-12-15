import Rule30.ForwardLoomOctetQueue

/-! One diagnostic replaces a physical pin after its sample.
All seven older slots survive. A flip propagates to every later
admission under the unchanged masks, including on the same-site
reread 24 ticks later. -/
namespace Rule30.ForwardLoom.Octet

def edit (x : Row) (k : Nat) (v : Bool) : Row :=
  fun j => if j=origin k then v else run x (10*k) j

def resume (x : Row) (k : Nat) (v : Bool) := view (edit x k v) (origin k)

variable {x y : Row} {p : Program} {n : Nat}

theorem centered (x : Row) (k : Nat) (v : Bool) : resume x k v=set (frame x k) v := by
  funext j
  rw [resume,view,edit,set,frame,view]
  split <;> split <;> first | rfl | omega

theorem Station.editable (g : Station x p n) (k : Nat) (v : Bool) :
    Station (resume x k v) p (n+k) := by
  obtain ⟨r,b,h⟩ := (g.after k).block
  rw [centered]
  refine ⟨?_,r,v,h.change v⟩
  intro j a
  rw [set,if_neg (by omega),(g.after k).base j a]

theorem Station.unchanged (g : Station x p n) (k : Nat) (v : Bool) (j : Nat) :
    age (resume x k v) (j+1)=age (frame x k) (j+1) := by
  obtain ⟨r,b,h⟩ := (g.after k).block
  rw [centered,(h.change v).read,h.read]

theorem Station.replayed (g : Station x p n) (k : Nat) (v : Bool) :
    run (edit x k v) 24 (origin k)=v ∧ run (edit x k v) 33 (origin k-2)=v := by
  have a := (g.editable k v).returned 0
  rw [pin,first,centered,set,if_pos rfl] at a
  have b : set (frame x k) v=view (edit x k v) (origin k) := (centered _ _ _).symm
  rw [b,view_run,view_run,view,view] at a
  simpa [origin] using a

theorem Station.complements (g : Station x p n) (h : Station y p n)
    (e : y 0=(!x 0)) (k : Nat) : pin y k=(!pin x k) := by
  induction k with
  | zero => rw [pin,pin,first,first,e]
  | succ k ih =>
    rw [g.admit,h.admit,ih]
    exact (by decide : ∀u v : Bool,((!u) ^^ v)=(!(u ^^ v))) _ _

theorem Station.propagates (g : Station x p n) (k h : Nat) :
    run (edit x k (!pin x k)) (10*h) (origin (k+h))=(!pin x (k+h)) := by
  have a := (g.after k).complements (g.editable k (!pin x k))
    (by rw [centered,set,if_pos rfl];rfl) h
  have z (w : Row) : pin (view w (origin k)) h=run w (10*h) (origin (k+h)) := by
    rw [pin,frame,view_run,view,view]
    congr 1;unfold origin;omega
  have d : pin x (k+h)=pin (frame x k) h := by rw [pin,add,pin]
  rw [resume,z,←d] at a
  exact a

theorem Station.retained (g : Station x p n) (k : Nat) (v : Bool) (j t : Nat)
    (l : j+t<7) : age (frame (resume x k v) t) (j+t+1)=age (frame x k) (j+1) := by
  induction t with
  | zero => rw [first];exact g.unchanged _ _ _
  | succ t ih =>
    rw [add,((g.editable k v).after t).shift (by omega)]
    exact ih (by omega)

end Rule30.ForwardLoom.Octet
