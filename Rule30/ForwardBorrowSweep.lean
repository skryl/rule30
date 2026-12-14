import Rule30.ForwardBorrowStock

/-!
The row at a reporting time contains the updated pair and the first
write of the following pair. Three ticks later the two loaded bits
return. Four ticks later the first write is visible and six ticks
later both original cells are visible. Sweep times depend on the
indices alone.
-/
namespace Rule30.Twin.Dual.Borrow
open RingScan
open Storage (Script select)

def width (n : Nat) := Storage.width (2*n+2)
def finish (n : Nat) := 2^width n
def stamp (n i : Nat) := Storage.stamp (2*n+2) (2*i+2)
def start (n : Nat) := stamp n n
def frame (x : Tape) (n i d : Nat) := atTime x (stamp n i+d)

variable {n m i k j d : Nat}

theorem room (a : i≤n+1) : port i+54≤width n := by
  unfold width port base Storage.width Storage.base;omega

theorem space (a : i≤n) : 4*i+6≤width n := by
  unfold width Storage.width Storage.base;omega

theorem wider (a : n≤m) : width n≤width m := Storage.wider (by omega)

theorem date_eq (a : i≤n) : stamp n i=finish n-(4*i+6) := by
  rw [stamp,Storage.date_eq (by omega),date,show 2*(2*i+2+1)=4*i+6 by omega]
  rfl

theorem window (a : i≤n) : stamp n i+(4*i+6)=finish n := by
  have b : width n<finish n := Nat.lt_two_pow_self
  rw [date_eq a];have := space a;omega

theorem order (a : i≤n) : stamp n i=start n+4*(n-i) := by
  have := window a
  have t := window (Nat.le_refl n)
  unfold start;omega

theorem chronology (a : n<m) (b : i≤n) (c : k≤m) :
    stamp n i+6<stamp m k := by
  have v := window b
  have w := window c
  have u := Nat.pow_le_pow_right (by decide : 0<2) (show width n+1≤width m by
    unfold width Storage.width Storage.base;omega)
  rw [Nat.pow_succ] at u
  have z : width m<finish m := Nat.lt_two_pow_self
  have l : 2*(4*k+6)≤width m := by unfold width Storage.width Storage.base;omega
  unfold finish at *
  omega

theorem sampled (x : Tape) (a : i≤n) (b : d≤6) (c : j<width n) :
    frame x n i d j=passes (stage x i) (6-d) j := by
  have t : width n<finish n := Nat.lt_two_pow_self
  have h := space a
  rw [frame,date_eq a,show finish n-(4*i+6)+d=date (width n) (4*i+(6-d)) by
    unfold date;unfold finish at *;omega]
  rw [observe _ _ _ _ (by omega) c,passes_add];rfl

theorem again (x : Tape) (a : n≤m) (b : i≤n) (u : d≤6) (c : j<width n) :
    frame x m i d j=frame x n i d j := by
  rw [sampled _ (by omega) u (Nat.lt_of_lt_of_le c (wider a)),sampled _ b u c]

theorem link_time (x : Tape) (a : n<m) (b : i≤n) (c : j<width n) :
    frame x m (i+1) 4 j=frame x n i 0 j := by
  rw [sampled _ (by omega) (by decide) (Nat.lt_of_lt_of_le c (wider (Nat.le_of_lt a))),
    sampled _ b (by decide) c,next];rfl

/-- The time from either intermediate observation to a subsequent report
implements the indicated number of scans on the entire earlier window.
This holds on a separate diagnostic tape as well. -/
theorem elapsed (x : Tape) (a : n<m) (b : i≤n) (u : d≤6) (c : j<width n) :
    atTime x (stamp m i-(stamp n i+d)) j=passes x d j := by
  let z := steps x (4*i+(6-d))
  have t : passes (stage z i) (6-d)=x := by
    rw [stage,← passes_add];exact reverse_cancel _ _
  have h (l : Nat) (r : l≤j) : x l=frame z n i d l :=
    ((sampled z (j:=l) b u (by omega)).trans (congrFun t l)).symm
  have same (v : Nat) : atTime x v j=atTime (frame z n i d) v j := by
    rw [run_eq,run_eq]
    exact local_steps _ _ (fun _ w _ => h _ w)
  have r : stamp n i+d≤stamp m i := by have := chronology a b (show i≤m by omega);omega
  rw [same,frame,following,Nat.add_sub_of_le r]
  have q := sampled z (show i≤m by omega) (d:=0) (by decide)
    (Nat.lt_of_lt_of_le c (wider (Nat.le_of_lt a)))
  rw [show 6-0=6-d+d by omega,passes_add,t] at q
  exact q

structure First (x : Tape) (i : Nat) (s : Bool) (d : Pair) : Prop where
  marker : x (port i+2)=s
  data : read x (port i)=interim s d

structure Both (x : Tape) (i : Nat) (s : Bool) (d : Pair) : Prop where
  marker : x (port i+1)=s
  data : read x (port i)=d

variable {x y : Tape} {s : Bool} {e f : Pair}

theorem read_eq (a : ∀ j<port i+54,y j=x j) : read y (port i)=read x (port i) := by
  rw [read,read,a _ (by omega),a _ (by omega)]

theorem First.agree (h : First x i s e) (a : ∀ j<port i+54,y j=x j) : First y i s e :=
  ⟨(a _ (by omega)).trans h.marker,(read_eq a).trans h.data⟩

theorem Both.agree (h : Both x i s e) (a : ∀ j<port i+54,y j=x j) : Both y i s e :=
  ⟨(a _ (by omega)).trans h.marker,(read_eq a).trans h.data⟩

theorem Output.agree (h : Output x (port i) s e) (a : ∀ j<port i+54,y j=x j) :
    Output y (port i) s e :=
  ⟨(a _ (by omega)).trans h.marker,(read_eq a).trans h.data,
    (a _ (by omega)).trans h.flag,(a _ (by omega)).trans h.sent⟩

variable {p : Script}

theorem Ready.first (a : Ready x p i s) : First (passes x 2) i s (p i) :=
  ⟨a.packet.sample.2.2.1,a.packet.sample.2.1⟩

theorem Ready.both (a : Ready x p i s) : Both (passes x 3) i s (p i) :=
  ⟨a.packet.sample.2.2.2.2,a.packet.sample.2.2.2.1⟩

theorem Ready.output (a : Ready x p i s) : Output (passes x 6) (port i) s (p i) :=
  a.packet.transfer.1

variable (h : Pair) (p : Script)

theorem raw_row (a : i≤n) :
    read (frame (seed h p) n i 6) (port i)=invert (p i) := by
  refine (read_eq (x:=stage (seed h p) i) ?_).trans (active h p i).packet.sample.1
  exact fun _ c => sampled _ a (by decide) (Nat.lt_of_lt_of_le c (room (by omega)))

theorem first_row (a : i≤n) :
    First (frame (seed h p) n i 4) i (address h p i) (p i) :=
  (active h p i).first.agree
    (fun _ c => sampled _ a (by decide) (Nat.lt_of_lt_of_le c (room (by omega))))

theorem loaded_row (a : i≤n) :
    Both (frame (seed h p) n i 3) i (address h p i) (p i) :=
  (active h p i).both.agree
    (fun _ c => sampled _ a (by decide) (Nat.lt_of_lt_of_le c (room (by omega))))

theorem output_row (a : i≤n) :
    Output (frame (seed h p) n i 0) (port i) (address h p i) (p i) :=
  (active h p i).output.agree
    (fun _ c => sampled _ a (by decide) (Nat.lt_of_lt_of_le c (room (by omega))))

theorem next_row (a : i≤n) :
    First (frame (seed h p) n i 0) (i+1) (select (address h p i) (p i)) (p (i+1)) :=
  (active h p i).transfer.first.agree
    (fun _ c => sampled _ a (by decide) (Nat.lt_of_lt_of_le c (room (by omega))))

end Rule30.Twin.Dual.Borrow
