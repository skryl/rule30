import Rule30.TwoSixValveTrack

/-!
Two co-moving probes suffice for the online search. The first
watches the previous tap. The second samples the candidate.
After success let the first catch up while the second keeps the
new tap under observation. The most recent inter-pulse interval
gives the new reference length.
-/
namespace Rule30.Two.Six.Valve.Track
open Ray.Field (Board Calibrated)

structure Line where
  width : Nat
  sites : Nat → Int
  ref : List Bool
  now : Nat

def Line.prev (u : Line) := if u.width=0 then 14 else u.sites (u.width-1)

def start : Line := ⟨0,fun _ => 14,[],0⟩

def ring (s : Board) (u : Line) (t : Nat) := pulse (Pipe.live s u.prev) u.ref (u.now+t)

def read (s : Board) (u : Line) (j : Int) (t : Nat) := Pipe.live s j (u.now+t)

def Adjacent (s : Board) (u : Line) (a b : Nat) :=
  ring s u a=true ∧ a<b ∧ ring s u b=true ∧ ∀ c, a<c → c<b → ring s u c=false

inductive Search (s : Board) (u : Line) : Int → Nat → Nat → Int → Nat → Prop where
  | found {j : Int} {a b : Nat} :
      Adjacent s u a b → read s u j b≠read s u j a → Search s u j a b j (b-a)
  | move {j k : Int} {a b c n : Nat} :
      Adjacent s u a b → read s u j b=read s u j a →
      Search s u (j-1) b c k n → Search s u j a c k n

structure Sound (s : Board) (u : Line) : Prop where
  good : Calibrated s
  sites : ∀ j, j<u.width → u.sites j=s.tap j
  clock : (u.width=0 ∧ u.ref=[]) ∨
    ∃ i, u.width=i+1 ∧ 2^i≤u.now ∧ u.ref=prior (Pipe.live s u.prev) u.now (2^i)

variable {s : Board} {u v : Line} {a b c n m : Nat} {j k d : Int}

theorem initial (h : Calibrated s) : Sound s start :=
  ⟨h,fun _ l => False.elim ((Nat.not_lt_zero _) l),.inl ⟨rfl,rfl⟩⟩

theorem Sound.prev (h : Sound s u) {i : Nat} (e : u.width=i+1) :
    u.prev=s.tap i := by
  rw [Line.prev,e,if_neg (by omega),Nat.add_sub_cancel,h.sites _ (by omega)]

theorem Sound.ghost (h : Sound s u) : ∃ z : Scout.Line, Scout.Sound s z ∧
    z.width=u.width ∧ z.prev=u.prev ∧ z.now=u.now := by
  have l : u.width≤u.now := by
    rcases h.clock with c|⟨i,c,b,_⟩
    · omega
    have := Nat.lt_two_pow_self (n:=i);omega
  refine ⟨⟨u.width,u.sites,Pipe.capture s (u.now-u.width),u.now⟩,
    ⟨h.good,h.sites,u.now-u.width,?_,fun _ _ => rfl⟩,rfl,rfl,rfl⟩
  exact (Nat.sub_add_cancel l).symm

theorem Sound.period (h : Sound s u) (t : Nat) :
    ring s u t=true ↔ 2^u.width ∣ t := by
  rcases h.clock with ⟨e,r⟩|⟨i,e,l,r⟩
  · simp [ring,r,pulse,prior,e]
  have f := antiperiod h.good i
  rw [ring,r,h.prev e,f.prior_eq l,e,f.detect (by omega) (by omega),Nat.add_sub_cancel_left]

theorem Sound.adjacent (h : Sound s u) (l : ring s u a=true) :
    Adjacent s u a (a+2^u.width) := by
  obtain ⟨z,g,e,_,_⟩ := h.ghost
  have p (t : Nat) : ring s u t=Scout.pulse s z t := by
    apply Bool.eq_iff_iff.mpr
    rw [h.period,g.period,e]
  have y := g.adjacent ((p a).symm.trans l)
  rw [e] at y
  unfold Adjacent
  simp only [p]
  exact y

theorem Adjacent.unique (e : Adjacent s u a b) (f : Adjacent s u a c) : b=c := by
  rcases Nat.lt_trichotomy b c with l|l|l
  · exact False.elim (Bool.noConfusion (e.2.2.1.symm.trans (f.2.2.2 _ e.2.1 l)))
  · exact l
  exact False.elim (Bool.noConfusion (f.2.2.1.symm.trans (e.2.2.2 _ f.2.1 l)))

theorem Search.unique (e : Search s u j a b k n) (f : Search s u j a c d m) :
    b=c ∧ k=d ∧ n=m := by
  induction e with
  | found g x =>
    cases f with
    | found r _ => rw [g.unique r];exact ⟨rfl,rfl,rfl⟩
    | move r y _ => rw [←g.unique r] at y;exact False.elim (x y)
  | move g x _ ih =>
    cases f with
    | found r y => rw [←g.unique r] at y;exact False.elim (y x)
    | move r _ v =>
      rw [←g.unique r] at v
      exact ih v

theorem Sound.begin (h : Sound s u) : s.tap u.width<u.prev := by
  obtain ⟨z,g,e,t,_⟩ := h.ghost
  rw [←e,←t]
  exact g.start

theorem Sound.rising (h : Sound s u) (a : Nat) :
    read s u (s.tap u.width) (a+2^u.width)≠read s u (s.tap u.width) a := by
  rw [read,read,←Nat.add_assoc]
  exact Mux.Boot.flip h.good _ _

theorem Sound.quiet (h : Sound s u) (a : Nat) (l : s.tap u.width<j) :
    read s u j (a+2^u.width)=read s u j a := by
  have t := (h.good.rays.shift u.width (u.now+a)).2 j l
  rw [Nat.one_mul,Nat.add_assoc] at t
  exact t

theorem Sound.hunt (h : Sound s u) (n : Nat) (g : ring s u a=true) :
    Search s u (s.tap u.width+↑n) a (a+2^u.width*(n+1)) (s.tap u.width) (2^u.width) := by
  induction n generalizing a with
  | zero =>
    simp only [Int.natCast_zero,Int.add_zero,Nat.zero_add,Nat.mul_one]
    have e := Search.found (h.adjacent g) (h.rising a)
    rw [Nat.add_sub_cancel_left] at e
    exact e
  | succ n ih =>
    have r := h.adjacent g
    have e := ih r.2.2.1
    rw [show a+2^u.width*(n+1+1)=a+2^u.width+2^u.width*(n+1) by
      rw [Nat.mul_succ];omega]
    refine .move r (h.quiet a (by omega)) ?_
    rw [show s.tap u.width+↑(n+1)-1=s.tap u.width+↑n by omega]
    exact e

def gap (s : Board) (u : Line) := (u.prev-s.tap u.width).toNat

theorem Sound.find (h : Sound s u) :
    Search s u (u.prev-1) 0 (2^u.width*gap s u) (s.tap u.width) (2^u.width) := by
  have t := h.begin
  have e := h.hunt (gap s u-1) ((h.period 0).mpr (Nat.dvd_zero _))
  rw [show s.tap u.width+↑(gap s u-1)=u.prev-1 by unfold gap;omega,
    Nat.sub_add_cancel (by unfold gap;omega),Nat.zero_add] at e
  exact e

end Rule30.Two.Six.Valve.Track
