import Rule30.CompassBellApertureSevenShoalEpoch

namespace Rule30.Watched.Control.Seven.Edge.Shoal
open Well (scanner Fires Config)

section
open Well
open Tag Well.Token

theorem unused (k m : Nat) (t : Stamp) (l : Scan.Line) (b : Bool) : ticket b∉board k m t l := by
  have miss (n : Nat) (a : Nat → Token) (h : ∀ i,a i≠ticket b) : ticket b∉cells n a := by
    induction n with
    | zero => simp [cells,parts]
    | succ n ih =>
      rw [longer]
      simp [ih,Ne.symm (h n)]
  unfold board first
  simp only [List.mem_append,List.mem_singleton,not_or]
  exact ⟨⟨⟨miss _ _ (by simp),by simp⟩,miss _ _ (by simp)⟩,by simp⟩

theorem initialLength {P : Profile} (σ : Engine P) (k m : Nat) (t : Stamp) (l : Scan.Line) :
    2^k ≤ ((scanner σ).encode (board k m t l)).length := by
  let a := scanner σ
  have count (xs : Tape) : xs.length≤(a.encode xs).length := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons b xs ih =>
      change (_::_).length≤(a.token b++a.encode xs).length
      rw [List.length_cons,List.length_append]
      have p : 0<(a.token b).length := by simp [Table.token];omega
      omega
  have z (n : Nat) (f : Nat → Token) : (cells n f).length=n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [longer,List.length_append,ih];rfl
  refine Nat.le_trans ?_ (count _)
  simp only [board,first,List.length_append,z,Scan.period]
  omega

end

def phase (w : Field) : Nat → Well.Time
  | 0 => 0
  | n+1 => w.next (phase w n)

theorem Advance.raw {s : Row} {w : Field} {σ : Device w} {a z : Config σ} (h : Advance σ s a z) :
    let y := iterateSource CTS.next a
    ∃ n r,r<n ∧ y n=z ∧ (query w s=true → Fires σ (output w s) (y r)) ∧
      ∀ i<n,(scanner σ).Mark (y i) ↔ i=r ∧ (detector w).fires s := by
  obtain ⟨d,u,p,l,h⟩ := h
  dsimp only
  by_cases f : query w s
  · rw [if_pos f] at h
    obtain ⟨e,v,g,m,w,k⟩ := h
    have q := l.add m
    change (scanner σ).Clear (CTS.next v) g z at k
    have o : iterateSource CTS.next a (d+e)=v := q.arrive 0
    have j (i : Nat) (u : i<d+e+(g+1)) (b : (scanner σ).Mark (iterateSource CTS.next a i)) :
        i=d+e := by
      obtain ⟨i0,c⟩ := q.shrink b
      apply Classical.byContradiction
      intro h0
      rw [show i-(d+e)=i-(d+e+1)+1 by omega] at c
      exact k.avoid (m:=i-(d+e+1)) (by omega) c
    refine ⟨d+e+(g+1),d+e,by omega,?_,fun _ => by rw [o];exact w,?_⟩
    · rw [q.arrive];exact k.arrive 0
    intro i y
    rw [firing,and_iff_right f]
    constructor
    · intro b
      have u := j i y b
      rw [u,o] at b
      exact ⟨u,w.mark.mp b⟩
    rintro ⟨rfl,b⟩
    rw [o];exact w.mark.mpr b
  rw [if_neg f] at h
  obtain ⟨e,k⟩ := h
  have q := l.add k
  exact ⟨d+e,0,by omega,q.arrive 0,fun u => False.elim (f u),
    fun i u => iff_of_false (q.avoid u) (fun g => f (((firing w _).mp g.2).1))⟩

variable {w : Field} {s : Row} {d m k t i : Nat}

theorem Window.runAll (h : Window w 0 s d m) (p : m≤2^k) (t : Nat) :
    Window w (phase w t) (run s t) (d+t) (m+2*t) ∧ m+2*t≤2^(k+t) := by
  induction t with
  | zero => exact ⟨h,p⟩
  | succ t ih =>
    obtain ⟨a,b⟩ := ih
    rw [Nat.mul_succ,←Nat.add_assoc m,←Nat.add_assoc d,←Nat.add_assoc k,Nat.pow_succ]
    exact ⟨a.advance,by have := a.short;omega⟩

abbrev trace (w : Field) (s : Row) (d m k : Nat) :=
  iterateSource CTS.next (Stable (machine w) 0 s d m k)

def Frame (w : Field) (s : Row) (d m k t i : Nat) :=
  trace w s d m k i=Stable (machine w) (phase w t) (run s t) (d+t) (m+2*t) (k+t)

def Span (w : Field) (s : Row) (d m k t i j r : Nat) :=
  let y := trace w s d m k
  i≤r ∧ r<j ∧ Frame w s d m k (t+1) j ∧
  (query w (run s t)=true →
    (y 0).tape.length≤r ∧ i+2^(k+t)≤r ∧ i+(y i).tape.length≤r ∧
      Fires (machine w) (output w (run s t)) (y r) ∧ (y r).phase.val=(output w (run s t)).toNat) ∧
  ∀ z,i≤z → z<j → ((scanner (machine w)).Mark (y z) ↔ z=r ∧ (detector w).fires (run s t))

private theorem join (a : Config (machine w)) (i j : Nat) :
    iterateSource CTS.next (iterateSource CTS.next a i) j=iterateSource CTS.next a (i+j) := by
  induction i generalizing a with
  | zero => rw [Nat.zero_add];rfl
  | succ i ih => rw [Nat.succ_add];exact ih _

theorem generated {b : Bool} {a : Nat} (f : Frame w s d m k t i)
    (g : Fires (machine w) b (trace w s d m k (i+a))) :
    let y := trace w s d m k
    (y 0).tape.length≤i+a ∧ i+2^(k+t)≤i+a ∧ i+(y i).tape.length≤i+a := by
  dsimp only
  constructor
  · unfold trace at g
    rw [←Well.playNext _ (fun _ => 0)] at g
    exact Well.produced (unused _ _ _ _ _) g
  rw [show trace w s d m k (i+a)=iterateSource CTS.next (trace w s d m k i) a by
    exact (join _ _ _).symm,f,←Well.playNext _ (fun _ => 0)] at g
  have b := Well.produced (unused _ _ _ _ _) g
  rw [f]
  exact ⟨Nat.add_le_add_left (Nat.le_trans (initialLength _ _ _ _ _) b) _,
    Nat.add_le_add_left b _⟩

theorem Frame.scan (f : Frame w s d m k t i) (h : Window w 0 s d m) (p : m≤2^k) :
    ∃ j r,Span w s d m k t i j r := by
  obtain ⟨a,b⟩ := h.runAll p t
  have u := a.epoch (machine w) b
  rw [←show _=_ from f] at u
  obtain ⟨n,r,l,g,y,z⟩ := u.raw
  have eq (j : Nat) : iterateSource CTS.next (trace w s d m k i) j=trace w s d m k (i+j) := join _ _ _
  simp only [eq] at g y z
  refine ⟨i+n,i+r,by omega,by omega,?_,?_,?_⟩
  · rw [Frame,g,phase,run,Nat.mul_succ,←Nat.add_assoc m,←Nat.add_assoc d,←Nat.add_assoc k]
  · intro q
    have e := y q
    obtain ⟨a,b,c⟩ := generated f e
    exact ⟨a,b,c,e,(congrArg Fin.val e.1).trans (port w _)⟩
  intro j e o
  have x := z (j-i) (by omega)
  rw [Nat.add_sub_of_le e] at x
  exact x.trans (and_congr (by omega) Iff.rfl)

end Rule30.Watched.Control.Seven.Edge.Shoal
