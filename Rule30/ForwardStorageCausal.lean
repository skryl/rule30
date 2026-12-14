import Rule30.ForwardStorageSweep

/-!
At any old record in any ordinary sweep, make a diagnostic copy and
alter only the two updated cells. Every earlier ray stays unchanged
at every tick. The next sweep picks exactly one of the new values to
compute the next write. The entire observed prefix, including both
substituted cells, returns two ticks after that decision.
-/
namespace Rule30.Twin.Dual.Storage
open RingScan

def edited (h : Pair) (p : Script) (n i : Nat) (e : Pair) :=
  write (frame (seed h p) n i) (base i) e

def later (h : Pair) (p : Script) (n i : Nat) (e : Pair) (m k : Nat) :=
  atTime (edited h p n i e) (stamp m (i+k)-stamp n i)

variable (h : Pair) (p : Script) (e : Pair) {n i m k j : Nat}

theorem before (n i t j : Nat) (a : j<base i+7) :
    atTime (edited h p n i e) t j=atTime (seed h p) (stamp n i+t) j := by
  rw [← following,run_eq,run_eq]
  exact local_steps _ _ (fun l _ _ => outside _ _ _ _ (by omega) (by omega))

theorem old (a : i≤n) (b : n<m) (u : j<width n) :
    later h p n i e m 0 j=edited h p n i e j :=
  retained _ b a u

theorem compare (a : i≤n) (u : j<width n) :
    edited h p n i e j=test h p i e j := by
  simp only [edited,test,write,replace,sampled _ a u]

theorem observed (a : i≤n) (b : n<m) (q : i+k≤m) (u : j<width n) :
    later h p n i e m k j=stage (test h p i e) k j := by
  rw [later,elapsed _ b a q u]
  exact Loop.prefix_equal (fun _ l => compare h p e a l) _ _ u

theorem updated (a : i≤n) (b : n<m) (q : i+k≤n+1) (t : i+1+k≤m) :
    View (later h p n i e m (k+1)) (i+1+k)
      (route p (i+1) (choice h p i e) k) (p (i+1+k)) :=
  (response h p i e k).agree (fun _ l => observed h p e a b (by omega)
    (Nat.lt_of_lt_of_le l (room (by omega))))

theorem law (a : i≤n) (b : n<m) :
    Link (edited h p n i e) (later h p n i e m 1) i := by
  let x := edited h p n i e
  have first : x (base i)=address h p i :=
    (outside _ _ _ _ (by omega) (by omega)).trans (swept h p a).marker
  have next : read x (base (i+1))=p (i+1) := by
    rw [← next_record h p a,read,read,distance]
    unfold x edited
    rw [outside _ _ _ _ (by omega) (by omega),outside _ _ _ _ (by omega) (by omega)]
  have data : read x (base i)=e := changed _ _ _
  have v := updated h p e a b (k:=0) (by omega) (by omega)
  change Link x _ _
  constructor
  · rw [first,data]
    exact (reroute h p i e).agree (fun _ u => observed h p e a b (by omega)
      (Nat.lt_of_lt_of_le u (room (by omega))))
  · rw [first,data];exact v.marker
  rw [next,v.data,v.marker]

theorem two_ticks (a : i≤n) (b : n<m) (u : j<width n) :
    atTime (later h p n i e m 1) 2 j=edited h p n i e j := by
  have t := chronology b i (i+1)
  have d := reverse_order (show i<m by omega)
  rw [later,following,show stamp m (i+1)-stamp n i+2=stamp m i-stamp n i by omega]
  exact retained _ b a u

theorem exact_choice (a : i≤n) (b : n<m) (f : Pair) :
    let result (d : Pair) := read (later h p n i d m 1) (base (i+1))
    result e=result f ↔ select (address h p i) e=select (address h p i) f := by
  have z (d : Pair) :
      read (later h p n i d m 1) (base (i+1))=toggle (select (address h p i) d) (p (i+1)) :=
    (updated h p d a b (k:=0) (by omega) (by omega)).data
  dsimp only
  rw [z e,z f]
  cases select (address h p i) e <;> cases select (address h p i) f <;>
    first | exact iff_of_true rfl rfl | apply iff_of_false _ (by decide)
  · exact fun q => (branches _).1 (congrArg Pair.a q)
  exact fun q => (branches _).1 (congrArg Pair.a q.symm)

end Rule30.Twin.Dual.Storage
