import Rule30.WatchHeadCanalCounterpointStrip

/-! A script is used only for intervention tests. The check with
no edits certifies that the entire history is a single orbit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint

abbrev Settings := List (Nat × Bool)

structure Stage where
  gap : Nat
  sites : Settings

structure Result where
  send : Bool
  station : Nat
  tail : Nat

def replace (b : Int) : Settings → Row → Row
  | [],x => x
  | (i,v)::a,x => replace b a (trial x (b+1+↑i) v)

def write : Settings → Nat → Nat
  | [],z => z
  | (i,v)::a,z => write a (Chime.put z i v)

theorem install (b : Int) (a : Settings) (t z : Nat) :
    replace b a (lay b t z)=lay b t (write a z) := by
  induction a generalizing z with
  | nil => rfl
  | cons h a ih =>
    rcases h with ⟨i,v⟩
    rw [replace,Chime.set,write,ih]

def play (b : Int) : List Stage → Row → Nat → Row
  | [],x,t => run x t
  | a::p,x,t =>
      if t<a.gap then run x t else play b p (replace b a.sites (run x a.gap)) (t-a.gap)

def cost (v : Result) : List Stage → Nat
  | [] => v.tail
  | a::p => a.gap+cost v p

def finish (v : Result) := if v.send then packet v.station else sealed v.station

def verify (v : Result) (plain : Bool) : List Stage → Nat → Nat → Bool
  | [],t,z => inspect (finish v) v.tail t z
  | a::p,t,z => inspect (fun t y =>
      let w := write a.sites y
      (!plain || w==y) && verify v plain p t w) a.gap t z

structure Reach (b : Int) (t k : Nat) (v : Result) (y : Nat → Row) : Prop where
  earlier : ∀i<k,Lower (y i) b (t+i) ∧ ¬hit (y i) b
  limit : Lower (y k) b (t+k)
  future : ∀i,y (k+i)=run (y k) i
  accepted : v.send=true → Pulse (y k) (b+41*↑v.station)
  rejected : v.send=false → Locked (y k) (b+41*↑v.station) 0

variable {p : List Stage} {t z : Nat} {v : Result} {plain : Bool}

theorem checked (h : verify v plain p t z=true) (b : Int) :
    Reach b t (cost v p) v (play b p (lay b t z)) ∧
      (plain=true → play b p (lay b t z)=run (lay b t z)) := by
  induction p generalizing t z with
  | nil =>
    rw [verify] at h
    obtain ⟨a,y,w,e⟩ := inspected h b
    refine ⟨⟨a.1,a.2,?_,?_,?_⟩,fun _ => rfl⟩
    · intro i
      rw [cost,play,play,run_add]
    · intro q
      rw [finish,if_pos q] at w
      rw [cost,play,e]
      exact ready w b
    intro q
    rw [finish,q,if_neg (by decide)] at w
    rw [cost,play,e]
    exact closed w b
  | cons a p ih =>
    rw [verify] at h
    obtain ⟨d,y,u,e⟩ := inspected h b
    simp only [Bool.and_eq_true] at u
    obtain ⟨r,l⟩ := ih u.2
    have s := install b a.sites (t+a.gap) y
    have atRest (i : Nat) :
        play b (a::p) (lay b t z) (a.gap+i)=
          play b p (lay b (t+a.gap) (write a.sites y)) i := by
      rw [play,if_neg (by omega),e,s,Nat.add_sub_cancel_left]
    rw [cost]
    refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
    · intro i h
      by_cases w : i<a.gap
      · rw [play,if_pos w];exact d.1 _ w
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt w)
      rw [atRest,←Nat.add_assoc]
      exact r.earlier j (by omega)
    · rw [atRest,←Nat.add_assoc]
      exact r.limit
    · intro i
      rw [Nat.add_assoc,atRest,atRest]
      exact r.future i
    · rw [atRest]
      exact r.accepted
    · rw [atRest]
      exact r.rejected
    intro q
    funext i
    by_cases w : i<a.gap
    · rw [play,if_pos w]
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt w)
    have g : write a.sites y=y := by simpa only [q,Bool.not_true,Bool.false_or,beq_iff_eq] using u.1
    rw [atRest,l q,g,run_add,e]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Counterpoint
