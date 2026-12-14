import Rule30.ForwardStorageClock

/-!
On each sweep the next two raw data cells are already present.
At the same elapsed tick on the next sweep the written value picks
exactly one to toggle. Two ticks later both previously written cells
are back, ready for another read on a later sweep.
-/
namespace Rule30.Twin.Dual.Storage
open RingScan

variable (h : Pair) (p : Script) {n i : Nat}

theorem swept (a : i≤n) :
    View (frame (seed h p) n i) i (address h p i) (p i) :=
  (ordinary h p i).agree (fun _ t => sampled _ a (Nat.lt_of_lt_of_le t (room (by omega))))

theorem next_record (a : i≤n) :
    read (frame (seed h p) n i) (base (i+1))=p (i+1) := by
  have t := room (show i+1≤n+2 by omega)
  rw [read,sampled _ a (by omega),sampled _ a (by omega)]
  exact (active h p (i+1)).packet.sample.1

theorem arrives (a : i≤n) :
    Sent (frame (seed h p) (n+1) (i+1)) i (address h p (i+1)) :=
  (relayed h p i).agree
    (fun _ t => sampled _ (by omega) (Nat.lt_of_lt_of_le t (room (by omega))))

theorem one_tick (a : i≤n) :
    read (atTime (seed h p) (stamp n i+1)) (base i)=p i := by
  let x := stage (seed h p) i
  have e (j : Nat) (b : j<base i+50) :
      atTime (seed h p) (stamp n i+1) j=scan x j := by
    have t : steps (frame (seed h p) n i) 1 j=steps (twice x) 1 j :=
      local_steps _ _ (fun k _ _ =>
        (sampled _ a (j:=k) (by have := room (show i≤n+2 by omega);omega)).trans
          (congrFun (next _ i) k))
    rw [← following,run_eq]
    exact t.trans (congrFun (invert (scan x)) _)
  rw [read,e _ (by omega),e _ (by omega)]
  exact (active h p i).packet.sample.2.1

theorem unwind (a : i≤n) (j : Nat) (b : j<width n) :
    atTime (seed h p) (stamp n i+2) j=stage (seed h p) i j := by
  rw [← following,run_eq]
  have t : steps (frame (seed h p) n i) 2 j=steps (stage (seed h p) (i+1)) 2 j :=
    local_steps _ _ (fun k _ _ => sampled _ a (by omega))
  rw [next,twice,cancel] at t
  exact t

theorem raw_again (a : i≤n) (j : Nat) (b : j<50) :
    atTime (seed h p) (stamp n i+2) (base i+j)=raw (p i) j := by
  have t := room (show i≤n+2 by omega)
  rw [unwind _ _ a _ (by omega)]
  exact (active h p i).packet.head _ b

theorem restored (a : i≤n) (j : Nat) (b : j<width n) :
    atTime (seed h p) (stamp (n+1) (i+1)+2) j=frame (seed h p) n i j := by
  rw [reverse_order (by omega)]
  exact again _ (by omega) a b

structure Link (x y : Tape) (i : Nat) : Prop where
  signal : Sent y i (select (x (base i)) (read x (base i)))
  address : y (base (i+1))=select (x (base i)) (read x (base i))
  change : read y (base (i+1))=toggle (y (base (i+1))) (read x (base (i+1)))

theorem Link.selected {x y : Tape} (l : Link x y i) :
    let v := y (base (i+1))
    let old := read x (base (i+1))
    let new := read y (base (i+1))
    select v new=(!select v old) ∧ select (!v) new=select (!v) old := by
  dsimp only
  rw [l.change]
  exact other _ _

theorem coupled (a : i≤n) :
    Link (frame (seed h p) n i) (frame (seed h p) (n+1) (i+1)) i := by
  have q := swept h p a
  have z := swept h p (show i+1≤n+1 by omega)
  constructor
  · rw [q.marker,q.data]
    exact (by rw [← show result h p i=toggle (address h p i) (p i) by rfl,
      ← decision];exact arrives _ _ a)
  · rw [q.marker,q.data,z.marker,decision]
    rfl
  rw [z.marker,z.data,next_record _ _ a]

theorem archive (n : Nat) (a : i≤n) :
    read (steps (atTime (seed h p) (start n)) (2*(n-i))) (base i)=result h p i := by
  rw [← run_eq,following]
  exact (swept h p a).data

end Rule30.Twin.Dual.Storage
