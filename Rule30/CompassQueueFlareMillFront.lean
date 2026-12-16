import Rule30.CompassQueueFlareMillVeto

/-!
The first station controls the entire western half line through
its first double zero. Even changing cells every tick ahead of
the allowed eastern boundary cannot affect that prefix.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill
open Center.Reverse (word short)
set_option Elab.async false

def edge (k t : Nat) : Int :=
  if t≤22 then base k+27-↑t else center (base k) (t-22)+5

def Front (x : Nat → Row) (k : Nat) :=
  Bell.Crest.Scan.Relay.Cell (x 0) (base k) true true ∧
  ∀ t i,i<edge k (t+1) → x (t+1) i=Rule30.step (x t) i

variable {x y : Nat → Row} {u v : Row} {t k : Nat} {a j : Int}

theorem Station.front (s : Station u k) : Front (run u) k :=
  ⟨Cut.Wide.cell s,fun _ _ _ => rfl⟩

private theorem share {n : Nat} (e : ∀ j<a+↑n,u j=v j) : word u a n=word v a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [word,word,e a (by omega),ih (fun j l => e j (by omega))]

private theorem carry (w : Wave u a t) (e : ∀ j<center a t+5,v j=u j) : Wave v a t := by
  refine ⟨fun j l => (e _ (by omega)).trans (w.1 _ l),?_⟩
  rw [share (u:=v) (v:=u) (n:=5) (a:=center a t) (by exact e)]
  exact w.2

theorem Front.initial (h : Front x k) (l : t≤22) (b : j<base k+27-↑t) :
    x t j=run (x 0) t j := by
  induction t generalizing j with
  | zero => rfl
  | succ t ih =>
    rw [h.2 _ _ (by rw [edge,if_pos l];exact b),run,Rule30.step,Rule30.step,
      ih (by omega) (by omega),ih (by omega) (by omega),ih (by omega) (by omega)]

theorem Front.wave (h : Front x k) (t : Nat) : Wave (x (22+t)) (base k) t := by
  induction t with
  | zero =>
    have q := h.1.armed.start (h.1.onset (by decide))
    apply carry q
    intro j l
    apply h.initial (by decide)
    rw [show center (base k) 0=base k by simp [center]] at l
    omega
  | succ t ih =>
    apply carry ih.next
    intro j l
    rw [←Nat.add_assoc]
    exact h.2 _ _ (by rw [edge,if_neg (by omega),show 22+t+1-22=t+1 by omega];exact l)

private theorem lowWest {n : Nat} (w : Wave u (site n) t)
    (a : t+2=flightTime n ∨ t+1=flightTime n) : u 1=false := by
  unfold Wave at w
  unfold flightTime at a
  rw [show center (site n) t=1 by unfold site center;omega] at w
  have mask : ∀ i : Fin 32,∀ j : Fin 2,
      (flight (16+j.val)).testBit i.val=true → i.val.testBit 0=false := by decide +kernel
  have h := mask ⟨word u 1 5,short ..⟩ ⟨t%26-16,by omega⟩
  dsimp only at h
  rw [show 16+(t%26-16)=t%26 by omega,Center.word_bit _ _ (by decide),
    Int.natCast_zero,Int.add_zero] at h
  exact h w.2

private theorem common {n : Nat} (f : Wave u (site n) t) (g : Wave v (site n) t)
    (e : t<flightTime n) (l : j≤2) : u j=v j := by
  by_cases b : j<center (site n) t
  · exact (f.1 _ b).trans (g.1 _ b).symm
  have a : 1≤j := by unfold center site at b;unfold flightTime at e;omega
  rcases show j=1 ∨ j=2 by omega with rfl|rfl
  · have z : t+2=flightTime n ∨ t+1=flightTime n := by
      unfold center site at b;unfold flightTime at *;omega
    exact (lowWest f z).trans (lowWest g z).symm
  by_cases u : t+2<flightTime n
  · exact (Column.incoming f u).trans (Column.incoming g u).symm
  exact (Column.contact f (by omega)).trans (Column.contact g (by omega)).symm

private theorem bounded (e : ∀ i<a,u i=v i) (l : j+↑t<a) : run u t j=run v t j := by
  induction t generalizing j with
  | zero => exact e _ (by omega)
  | succ t ih => rw [run,run,Rule30.step,Rule30.step,ih (by omega),ih (by omega),ih (by omega)]

theorem Front.agree (f : Front x k) (g : Front y k) (e : t≤event k) (l : j≤2) :
    x t j=y t j := by
  by_cases z : t≤22
  · have u : j<base k+27-↑t := by unfold base;omega
    rw [f.initial z u,g.initial z u]
    apply bounded (a:=base k+26)
    · exact fun i v => (f.1 i v).trans (g.1 i v).symm
    unfold base;omega
  have a := f.wave (t-22)
  have b := g.wave (t-22)
  rw [Nat.add_sub_of_le (by omega),show base k=site (22*k) by unfold base site;omega] at a b
  exact common a b (by unfold event at e;unfold flightTime;omega) l

theorem protectedReport (s : Station u k) (h : Front x k) :
    First (double (fun t => x t 2)) (event k) := by
  obtain ⟨⟨a,b,c⟩,e⟩ := s.pair
  refine ⟨⟨a,?_,?_⟩,?_⟩
  · exact (h.agree s.front (by omega) (by decide)).trans b
  · exact (h.agree s.front (Nat.le_refl _) (by decide)).trans c
  rintro t l ⟨g,m,n⟩
  exact e t l ⟨g,(s.front.agree h (by omega) (by decide)).trans m,
    (s.front.agree h (by omega) (by decide)).trans n⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill
