import Rule30.ForwardStorageEpoch

/-!
Every subsequent sweep recovers the changed cells. In a default
suffix the two possible selected values give different writes forever.
Changing the unselected cell alone leaves all those decisions equal.
-/
namespace Rule30.Twin.Dual.Storage
open RingScan

def seen (h : Pair) (p : Script) (n i : Nat) (e : Pair) (m j : Nat) :=
  atTime (alternative h p n i e) (dateAfter n m j)

def port (i : Nat) (s : Bool) := if s then base i+29 else base i+7

theorem single (x : Tape) (i : Nat) (s : Bool) (j : Nat) :
    write x (base i) (toggle s (read x (base i))) j=
      if j=port i s then !(x j) else x j := by
  by_cases u : j=base i+7
  · subst j;cases s <;> simp [write,replace,read,toggle,port]
  by_cases v : j=base i+29
  · subst j;cases s <;> simp [write,replace,read,toggle,port]
  rw [outside _ _ _ _ u v]
  cases s <;> simp [port,u,v]

variable (h : Pair) (p : Script) {n i m k : Nat}

theorem one_site (a : i≤n) (s : Bool) (j : Nat) :
    let x := atTime (prime h p n) (stamp n i)
    atTime (alternative h p n i (toggle s (result h p i))) (stamp n i) j=
      if j=port i s then !(x j) else x j := by
  have v : read (atTime (prime h p n) (stamp n i)) (base i)=result h p i := by
    rw [actual _ _ a];exact (ordinary _ _ _).data
  dsimp only
  rw [substitute _ _ a,← v,single]

theorem recovered (a : i≤n) (b : i≤m) (e : Pair) :
    read (seen h p n i e m i) (base i)=e := by
  have t := room (show i≤m+2 by omega)
  have q (j : Nat) (u : j<width m) : seen h p n i e m i j=test h p i e j :=
    unrestricted _ _ a (k:=0) b e u
  rw [read,q _ (by omega),q _ (by omega)]
  exact changed _ _ _

theorem next_view (a : i≤n) (b : i+1+k≤m) (e : Pair) :
    View (seen h p n i e m (i+1+k)) (i+1+k)
      (route p (i+1) (choice h p i e) k) (p (i+1+k)) := by
  apply (response h p i e k).agree
  intro j l
  rw [seen,show i+1+k=i+(k+1) by omega]
  exact unrestricted _ _ a (by omega) _ (Nat.lt_of_lt_of_le l (room (by omega)))

theorem selected (a : i≤n) (b : i+1≤m) (e : Pair) :
    Sent (seen h p n i e m (i+1)) i (select (address h p i) e) :=
  (reroute h p i e).agree
    (fun _ l => unrestricted _ _ a b _ (Nat.lt_of_lt_of_le l (room (by omega))))

theorem injective (s t : Bool) (d : Pair) : toggle s d=toggle t d ↔ s=t := by
  cases s <;> cases t <;> first | exact iff_of_true rfl rfl | apply iff_of_false _ (by decide)
  · exact fun q => (branches _).1 (congrArg Pair.a q)
  exact fun q => (branches _).1 (congrArg Pair.a q.symm)

theorem lasting (a : i≤n) (b : i+1+k≤m) (u : ∀ j≥i+1,p j=blank) (e f : Pair) :
    read (seen h p n i e m (i+1+k)) (base (i+1+k))=
      read (seen h p n i f m (i+1+k)) (base (i+1+k)) ↔
      select (address h p i) e=select (address h p i) f := by
  rw [(next_view _ _ a b e).data,(next_view _ _ a b f).data,injective,persistent _ _ u]
  rfl

theorem sensitive (a : i≤n) (b : i+1+k≤m) (u : ∀ j≥i+1,p j=blank) (s : Bool) :
    read (seen h p n i (toggle s (result h p i)) m (i+1+k)) (base (i+1+k))≠
      read (frame (seed h p) m (i+1+k)) (base (i+1+k)) ↔ s=address h p i := by
  have z : frame (seed h p) m (i+1+k)=seen h p n i (result h p i) m (i+1+k) := by
    rw [seen,natural _ _ a,back_on_clock]
  rw [z,Ne,lasting _ _ a b u]
  cases s <;> cases address h p i <;> simp [select,toggle]

end Rule30.Twin.Dual.Storage
