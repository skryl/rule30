import Rule30.HiddenTileBirchStream

/-! Each diagnostic intervention acts on the actual moving head.
Every possible true-head parse disappears at that tick, including
hypothetical longer tapes outside the active stage. -/
namespace Rule30.HiddenTile.Birch
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fast (Clock precision)
open Flare.Retry (middle child)
open Reed (launchClock)
open Ruler (frame)

variable {c : Clock} {x y : Row} {a b : Bool} {j n : Nat} {w : Word}

theorem headTest (h : c.parse x j (true::w)=true) :
    c.check x (2^j+2^(j+1)) (j+2)=true := by
  let m := c.offset (launch j (true::w)) (precision j (true::w))
  have l : j+2≤precision j (true::w) := by unfold precision;omega
  have e : c.check (c.row m) (2^j+2^(j+1)) (j+2)=true := by
    rw [c.test,show m=c.offset (launch j (true::w)) (precision j (true::w)) from rfl,
      c.offset_age]
    obtain ⟨k,v⟩ := Nat.pow_dvd_pow 2 l
    rw [v,Nat.mul_assoc,Nat.add_mul_mod_self_left,Flare.Key.digits,
      Nat.mod_eq_of_lt (by rw [Nat.pow_succ,Nat.pow_succ]
                           have p := Nat.two_pow_pos j
                           omega)]
    rfl
  rw [Clock.parse,Clock.check,c.band] at h
  rw [Clock.check,c.band] at e ⊢
  intro i p u
  exact (h i (Int.lt_of_le_of_lt (Flare.Late.contained _ l) p) u).trans (e i p u)

theorem prefixDigit {k : Nat} (h : c.parse x j (true::w)=true) (l : k≤j+1) :
    c.check x (2^j) k=true := by
  let m := c.offset (2^j+2^(j+1)) (j+2)
  have r : c.check (c.row m) (2^j) k=true := by
    rw [c.test,show m=c.offset (2^j+2^(j+1)) (j+2) from rfl,c.offset_age,
      Nat.pow_succ 2 (j+1)]
    obtain ⟨d,v⟩ := Nat.pow_dvd_pow 2 l
    rw [v,Nat.mul_assoc _ d,Nat.mul_assoc (2^k),Nat.add_mul_mod_self_left,
      Nat.add_mul_mod_self_left]
  have f := headTest h
  rw [Clock.check,c.band] at r f ⊢
  intro i p u
  exact (f i (Int.lt_trans (c.decreasing (by omega : k<j+2)) p) u).trans (r i p u)

theorem noTrue (h : c.parse x j (true::w)=true) (k : Nat) (v : Word) :
    c.parse (Mast.flip x (c.tap (j+1))) k (true::v)≠true := by
  intro g
  have cmp (r : Nat) (p : r≤j+1) (q : r≤k+1) :
      2^j%2^r=2^k%2^r := by
    have a := prefixDigit h p
    have b := prefixDigit g q
    have z : c.matchesAt (c.row (c.offset (2^j) r)) (c.row (c.offset (2^k) r)) r=true := by
      rw [Clock.check,c.band] at a b
      rw [c.band]
      intro i u s
      have t := Flare.Late.contained c p
      rw [←a i u s,←b i u s,Mast.flip,if_neg (by omega)]
    have e := (c.residue ..).mp z
    have z' : (c.E+c.offset (2^j) r)%2^r=(c.E+c.offset (2^k) r)%2^r := by
      rw [←Nat.add_mod_mod,←Nat.add_mod_mod c.E (c.offset (2^k) r),e]
    rwa [c.offset_age,c.offset_age,Nat.add_mul_mod_self_left,Nat.add_mul_mod_self_left] at z'
  have u (i : Nat) : 2^i<2^(i+1) := by rw [Nat.pow_succ];have p := Nat.two_pow_pos i;omega
  rcases Nat.lt_trichotomy j k with l|l|l
  · have e := cmp (j+1) (by omega) (by omega)
    rw [Nat.mod_eq_of_lt (u j),Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 l)] at e
    exact Nat.ne_of_gt (Nat.two_pow_pos j) e
  · subst k
    have f := headTest h
    have b := headTest g
    rw [Clock.check,c.band] at f b
    have q : c.tap (j+1)≤c.d := by unfold Clock.tap;omega
    have e := (b _ (c.decrease _) q).trans (f _ (c.decrease _) q).symm
    simp [Mast.flip] at e
  have e := cmp (k+1) (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (u k),Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 l)] at e
  exact Nat.ne_of_gt (Nat.two_pow_pos k) e.symm

def At (c : Clock) (x : Row) (n j : Nat) (w : Word) (t r : Nat) :=
  Reads c x n j (true::w) ∧ t=2*n ∧ (r:Int)=c.tap (j+1)+↑t ∧
  run x t r=Flare.Key.polarity c j ∧
  ∀ k v,c.parse (fun i => Mast.altered x t r (i+↑t)) k (true::v)≠true

theorem Ready.contact {t r : Nat} (g : Ready x a b y)
    (h : Reads (launchClock a b) x n j (true::w))
    (u : Flare.Retry.Anchor.Duet.Site (launchClock a b) n j t ↑r)
    (l : t≤790) (z : r≤849) : At (launchClock a b) x n j w t r := by
  have p : t=2*n := u.1
  have e : run x t r=Flare.Key.polarity (launchClock a b) j :=
    (g.agree _ _ (by omega) (by omega)).trans u.2.2.1
  refine ⟨h,p,u.2.1,e,?_⟩
  have f : (fun i : Int => Mast.altered x t r (i+↑t))=
      Mast.flip (frame x (2*n)) ((launchClock a b).tap (j+1)) := by
    funext i
    rw [Mast.altered,Mast.flip,Mast.flip,frame,←p,u.2.1]
    simp only [Int.add_left_inj]
  rw [f]
  exact noTrue h.1

theorem Ready.initialSite (g : Ready x true b y) :
    At (launchClock true b) x 0 0 [b] 0 77 :=
  g.contact g.start (Reed.initialSite b) (by decide) (by decide)

theorem Ready.writerSite (g : Ready x a true y) :
    At (launchClock a true) x (middle a) 3 [] (Mast.writing a) (Mast.site a) :=
  g.contact g.write (Reed.writerSite a) (by cases a <;> decide) (by cases a <;> decide)

theorem Ready.childSite (g : Ready x a true y) :
    At (launchClock a true) x (Flare.Retry.last a true) 6 [] (Mast.reading a) 849 :=
  g.contact g.read (Reed.childSite a) (by cases a <;> decide) (by decide)

end Rule30.HiddenTile.Birch
