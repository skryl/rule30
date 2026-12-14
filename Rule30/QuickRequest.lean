import Rule30.QuickProbe

/-!
The left input supplies independent requests for rounds 0, 1, 2, ...
The right input is the live processor. An absent request stream
leaves it running with both reply detectors permanently quiet.
-/
namespace Rule30.Quick.Priority

def connect (g f : Nat → Bool) : Row := fun i =>
  if i≤ -34 ∧ (-34-i)%8=0 then wire f i ^^ g ((-34-i).toNat/8) else wire f i

variable {f g : Nat → Bool} {n : Nat}

theorem request_bit (g f : Nat → Bool) (n : Nat) :
    connect g f (request n)=(wire f (request n) ^^ g n) := by
  rw [connect,if_pos (by unfold request date;omega),
    show (-34-request n).toNat/8=n by unfold request date;omega]

theorem payload (g f : Nat → Bool) (k : Nat) : connect g f (site k)=f k := by
  rw [connect,if_neg (by omega),input]

theorem silent (a : ∀ n, g n=false) (f : Nat → Bool) : connect g f=wire f := by
  funext i
  simp [connect,a]

theorem First.front (a : First g n) (f : Nat → Bool) :
    Rightmost (connect g f) (wire f) (request n) := by
  constructor
  · rw [request_bit,a.1];simp
  intro i hi
  rw [connect]
  split
  · rw [a.2 _ (by unfold request date at hi;omega)]
    simp
  rfl

theorem First.asked (a : First g n) (h : First f 0) :
    FirstAt watch (connect g f) (date n) ∧
      (∀ b : Bool, FirstAt (answer b) (connect g f) (date n) ↔
        run (wire f) (date n) 9=b) ∧
      (∀ t≤date n, ∀ i : Int, -7<i → run (connect g f) t i=run (wire f) t i) := by
  obtain ⟨w,u,_⟩ := h.reply (a.front f)
  refine ⟨w,?_,?_⟩
  · intro b
    rw [FirstAt,u]
    exact ⟨And.left,fun e => ⟨e,fun t ht z => w.2 t ht (detected z)⟩⟩
  intro t ht i hi
  exact ((a.front f).after t).2 i (by unfold request;omega)

theorem First.yes (a : First g n) (h : First f 0) :
    FirstAt (answer true) (connect g f) (date n) ↔
      (lamp 0).fires (run (wire f) (date n)) := h.sampled (a.front f)

theorem First.no (a : First g n) (h : First f 0) :
    FirstAt (answer false) (connect g f) (date n) ↔
      ¬(lamp 0).fires (run (wire f) (date n)) := by
  rw [←a.yes h,(a.asked h).2.1,(a.asked h).2.1]
  simp

theorem empty (a : ∀ n, g n=false) (h : First f 0) :
    ¬watch.eventually (connect g f) ∧ ∀ b, ¬(answer b).eventually (connect g f) := by
  rw [silent a]
  exact ⟨h.wait,fun _ ⟨t,p⟩ => h.wait ⟨t,detected p⟩⟩

theorem responds (h : First f 0) (g : Nat → Bool) :
    watch.eventually (connect g f) ↔ ∃ n, g n=true := by
  rcases alternatives g with a|⟨n,a⟩
  · exact iff_of_false (empty a h).1 (fun ⟨n,b⟩ => by rw [a n] at b;contradiction)
  exact iff_of_true ⟨_,(a.asked h).1.1⟩ ⟨n,a.1⟩

theorem at_date (h : First f 0) (g : Nat → Bool) (n : Nat) :
    FirstAt watch (connect g f) (date n) ↔ First g n := by
  refine ⟨?_,fun a => (a.asked h).1⟩
  intro p
  rcases alternatives g with a|⟨m,a⟩
  · exact False.elim ((empty a h).1 ⟨_,p.1⟩)
  have u := (a.asked h).1
  by_cases lt : date m<date n
  · exact False.elim (p.2 _ lt u.1)
  by_cases gt : date n<date m
  · exact False.elim (u.2 _ gt p.1)
  rw [show n=m by unfold date at lt gt;omega]
  exact a

def call (n : Nat) (i : Nat) := decide (i=n)

theorem one (n : Nat) : First (call n) n :=
  ⟨by simp [call],fun _ hi => decide_eq_false (by omega)⟩

theorem First.both (h : First f 0) (n : Nat) :
    (∃ i, n≤i ∧ i<n+17 ∧ FirstAt (answer true) (connect (call i) f) (date i)) ∧
    (∃ i, n≤i ∧ i<n+9 ∧ FirstAt (answer false) (connect (call i) f) (date i)) := by
  obtain ⟨⟨i,l,u,p⟩,⟨j,v,w,q⟩⟩ := h.live n
  refine ⟨⟨i,l,u,((one i).yes h).mpr ?_⟩,⟨j,v,w,((one j).no h).mpr ?_⟩⟩
  · rw [show date i=21+8*i+6 by unfold date;omega]
    exact p.2.1
  rw [show date j=21+(8*j+6) by unfold date;omega]
  exact q

end Rule30.Quick.Priority
