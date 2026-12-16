import Rule30.ForwardLoomBobbinLocalCheck

/-! Prefix motion over a recurrent carrier is monotone. The cut
therefore becomes stationary in at most as many periods as the
carrier has highs, even when initially placed inside a plate. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Local
open Action (act below rep)
set_option Elab.async false

structure Carrier (s w : Tape) : Prop where
  home : below w s=w
  fixed : ∀x : Tape, x <+: w → below x s=x → test (act x s)=true

variable {s w x y : Tape}

theorem carrier (h : below w s=w) (e : check s 0 0 w=true) : Carrier s w := by
  refine ⟨h,?_⟩
  rintro x ⟨y,rfl⟩ t
  exact checked e (by rw [t])

theorem Carrier.join (l : Carrier s x) (r : Carrier (act x s) y) :
    Carrier s (x++y) := by
  refine ⟨by rw [below.product,l.home,r.home],?_⟩
  rintro u ⟨v,e⟩ k
  rcases List.append_eq_append_iff.mp e with ⟨a,b,_⟩|⟨a,b,c⟩
  · exact l.fixed u ⟨a,b.symm⟩ k
  rw [b,below.product,l.home,List.append_cancel_left_eq] at k
  rw [b,Action.append]
  exact r.fixed a ⟨v,c.symm⟩ k

theorem ordered (s : Tape) (h : x <+: y) : below x s <+: below y s := by
  obtain ⟨u,rfl⟩ := h
  exact ⟨_,(below.product x u s).symm⟩

theorem Carrier.back (h : Carrier s w) (n : Nat) : below w (rep s n)=w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep.back,below.append,ih,h.home]

theorem Carrier.stays (h : Carrier s w) (l : x <+: w) (n : Nat) :
    below x (rep s n) <+: w := by
  have g := ordered (rep s n) l
  rw [h.back] at g
  exact g

theorem settles (f : Nat → Tape) (step : ∀n, f (n+1)=below (f n) s)
    (inside : ∀n,f n <+: w) :
    ∃k≤w.length, f (k+1)=f k := by
  apply Classical.byContradiction
  intro no
  have change (n : Nat) (l : n≤w.length) : f (n+1)≠f n :=
    fun e=>no ⟨n,l,e⟩
  rcases List.prefix_or_prefix_of_prefix (inside 0) (inside 1) with a|a
  · have up (n : Nat) : f n <+: f (n+1) := by
      induction n with
      | zero => exact a
      | succ n ih =>
        have t := ordered s ih
        rw [←step n,←step (n+1)] at t
        exact t
    have grow (n : Nat) (l : n≤w.length+1) : n≤(f n).length := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        have e := ih (by omega)
        have z : ¬(f (n+1)).length≤(f n).length :=
          fun g=>change n (by omega) ((up n).eq_of_length_le g).symm
        omega
    have e := grow (w.length+1) (by omega)
    have z := (inside (w.length+1)).length_le
    omega
  · have down (n : Nat) : f (n+1) <+: f n := by
      induction n with
      | zero => exact a
      | succ n ih =>
        have t := ordered s ih
        rw [←step n,←step (n+1)] at t
        exact t
    have shrink (n : Nat) (l : n≤w.length+1) : n+(f n).length≤w.length := by
      induction n with
      | zero => simpa using (inside 0).length_le
      | succ n ih =>
        have e := ih (by omega)
        have z : ¬(f n).length≤(f (n+1)).length :=
          fun g=>change n (by omega) ((down n).eq_of_length_le g)
        omega
    have e := shrink (w.length+1) (by omega)
    omega

theorem Carrier.still (h : Carrier s w) (l : x <+: w) :
    let u := below x (rep s w.length)
    below u s=u := by
  let f (n : Nat) := below x (rep s n)
  have a (n : Nat) : f (n+1)=below (f n) s := by
    rw [show f (n+1)=below x (rep s (n+1)) from rfl,rep.back,below.append]
  obtain ⟨k,u,e⟩ := settles f a (h.stays l)
  have g (m : Nat) : below (f (k+m)) s=f (k+m) := by
    induction m with
    | zero => rw [Nat.add_zero,←a,e]
    | succ m ih => rw [Nat.add_succ,a,ih,ih]
  have z := g (w.length-k)
  rw [Nat.add_sub_of_le u] at z
  exact z

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Local
