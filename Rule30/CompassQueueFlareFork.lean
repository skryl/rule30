import Rule30.CompassQueueBinaryEdge

/-! A single discrepancy strictly between taps prevents every deep
parse. If the intended configuration fits above it, its own parse
and its unique legal duration survive. The same cut can serve at
every later command whose comparisons still fit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Binary.Broken
open Fast (Clock shape raw)
open Pulse (Word)
open Ruler (frame)

variable {c : Clock} {x : Row} {n j r m : Nat} {i : Int} {u : Word}

theorem later (h : Broken c x n r i) (t : Nat) :
    Broken c (frame x (c.P*t)) (n+t) r i := by
  rw [Broken,c.add]
  exact ⟨Ruler.front h.1 _,h.2⟩

theorem compare (h : Broken c x n r i)
    (e : c.E+n=age j u) (l : u.length≤capacity c m j) (f : bits c m j u≤r)
    (k : Nat) (v : Word) : parse c m x k v=true ↔ k=j ∧ v=u := by
  have transfer (b : bits c m k v≤r) :
      parse c m x k v=true ↔ parse c m (c.row n) k v=true := by
    have g : i<c.tap (bits c m k v) := by
      rcases Nat.eq_or_lt_of_le b with z|z
      · rw [z];exact h.2.2
      exact Int.lt_trans h.2.2 (c.decreasing z)
    rw [parse,parse,Clock.check,Clock.check,c.band,c.band]
    exact forall_congr' fun p => forall_congr' fun a => forall_congr' fun _ =>
      by rw [h.1.2 p (Int.lt_trans g a)]
  constructor
  · intro p
    obtain ⟨a,b⟩ := (parsed c e l k v).mp ((transfer (shallow h p)).mp p)
    exact ⟨a.symm,b⟩
  rintro ⟨rfl,rfl⟩
  exact (transfer f).mpr ((parsed c e l ..).mpr ⟨rfl,rfl⟩)

theorem waitEq (h : Broken c x n r i) (s : List Nat) (k : Nat) (b : Bool) (w : Word) :
    wait c s x k b w=wait c s (c.row n) k b w := by
  have d : i<c.d := Int.lt_of_lt_of_le h.2.2 (by unfold Clock.tap;omega)
  have t : table c s.sum x=table c s.sum (c.row n) := by
    unfold table
    congr 1
    funext a
    exact h.1.2 _ (by omega)
  rw [wait,wait,t]

theorem live {b : Bool} {p : CTS.Program} (h : Broken c x n r i) (g : Loaded c p)
    (e : c.E+n=age j (b::u)) (l : (b::u).length≤capacity c (raw p).length j)
    (f : bits c (raw p).length j (b::u)≤r) (t : Nat) :
    Move c (shape p) x t ↔ t=cost p j b u := by
  have a : (shape p).sum=(raw p).length := Fast.size _
  constructor
  · rintro ⟨k,d,v,q,rfl⟩
    rw [a] at q
    obtain ⟨rfl,y⟩ := (h.compare e l f k _).mp q
    obtain ⟨rfl,rfl⟩ := List.cons.inj y
    rw [h.waitEq,duration c g]
  rintro rfl
  exact ⟨j,b,u,by rw [a];exact (h.compare e l f ..).mpr ⟨rfl,rfl⟩,
    by rw [h.waitEq,duration c g]⟩

theorem terminal (h : Broken c x n r i) (e : c.E+n=age j [])
    (s : List Nat) (f : bits c s.sum j []≤r) (t : Nat) : ¬Move c s x t := by
  rintro ⟨k,b,v,q,_⟩
  exact List.cons_ne_nil _ _ ((h.compare e (Nat.zero_le _) f k _).mp q).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Binary.Broken
