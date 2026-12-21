import Rule30.BobbinLogicReturnCyclerTwinLost

/-! Halting queries for a passing table at a radix with a nontrivial
factor prime to five depend only on a bounded neighborhood. The
bound is independent of the time allowed in the query. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
open Turing
open Energy (mass)
set_option Elab.async false

def Share : Nat → List Bool → List Bool → Prop
  | 0, _, _ => True
  | n+1, x, y => x.headD false=y.headD false ∧ Share n x.tail y.tail

theorem Share.push {n : Nat} {x y : List Bool} (h : Share n x y) (d : Bool) :
    Share (n+1) (d::x) (d::y) := ⟨rfl,h⟩

variable {σ : Type} {p : Table σ} {u : Program σ} {c t z : Config σ}
  {l r n m B : Nat} {d : Move σ}

theorem Path.append {i j : Nat} (g : Path p c t l r) (a : Path p t z i j) :
    Path p c z (l+i) (r+j) := by
  induction g with
  | stop => simpa only [Nat.zero_add] using a
  | left e f _ ih => rw [Nat.succ_add];exact .left e f (ih a)
  | right e f _ ih => rw [Nat.succ_add];exact .right e f (ih a)

theorem Path.goLeft (g : Path p z c l r) (e : p c.state c.head=some d) (f : d.left=true) :
    Path p z (Turing.advance d c) (l+1) r :=
  g.append (Path.left e f (Path.stop _))

theorem Path.goRight (g : Path p z c l r) (e : p c.state c.head=some d) (f : d.left=false) :
    Path p z (Turing.advance d c) l (r+1) :=
  g.append (Path.right e f (Path.stop _))

def Small (u : Program σ) (m B : Nat) :=
  ∀ s i west, mass (unitAt (u.layout s i) west)<m^B

theorem Path.window (a : passes p u) (b : m%5≠0) (f : m ∣ u.radix) (q : Small u m B)
    (g : Path p z c l r) (west : Bool)
    (s : c.state=t.state) (i : c.head=t.head)
    (o : stack (!west) c=stack (!west) t)
    (h : Share (n+1) (stack west c) (stack west t))
    (dist : n+away (!west) l r=B+away west l r) (time : Nat) :
    HaltsBy p c time ↔ HaltsBy p t time := by
  induction time generalizing c t l r n with
  | zero => simp only [HaltsBy,s,i]
  | succ time ih =>
    have key : p c.state c.head=p t.state t.head := by rw [s,i]
    cases e : p c.state c.head with
    | none => simp only [HaltsBy,←key,e]
    | some d =>
      cases n with
      | zero =>
        have j : gap west l r=B := by
          cases west <;> simp only [gap,away,Bool.not_true,Bool.not_false,Bool.false_eq_true,
            if_true,if_false] at dist ⊢ <;> omega
        have w := g.vanish a (by rw [e];rfl) west b f (by rw [j];exact q _ _ _)
        exact erased a west s i o w h.1 _
      | succ n =>
        rw [HaltsBy,HaltsBy,←key,e]
        cases west <;> simp only [away,stack,Bool.not_true,Bool.not_false,Bool.false_eq_true,
          if_true,if_false] at o h dist
        · cases j : d.left
          · apply ih (g.goRight e j) (n:=n)
            · simp only [Turing.advance,Turing.step,j,Bool.false_eq_true,if_false]
            · simpa only [Turing.advance,Turing.step,j,Bool.false_eq_true,if_false] using h.1
            · simp [Turing.advance,Turing.step,j,stack,o]
            · simpa only [Turing.advance,Turing.step,j,stack,Bool.false_eq_true,if_false] using h.2
            · change n+(r+1)=B+l
              omega
          · apply ih (g.goLeft e j) (n:=n+2)
            · simp only [Turing.advance,Turing.step,j,if_true]
            · simp [Turing.advance,Turing.step,j,o]
            · simp [Turing.advance,Turing.step,j,stack,o]
            · simpa [Turing.advance,Turing.step,j,stack] using h.push d.write
            · change n+2+r=B+(l+1)
              omega
        · cases j : d.left
          · apply ih (g.goRight e j) (n:=n+2)
            · simp only [Turing.advance,Turing.step,j,Bool.false_eq_true,if_false]
            · simp [Turing.advance,Turing.step,j,o]
            · simp [Turing.advance,Turing.step,j,stack,o]
            · simpa [Turing.advance,Turing.step,j,stack] using h.push d.write
            · change n+2+l=B+(r+1)
              omega
          · apply ih (g.goLeft e j) (n:=n)
            · simp only [Turing.advance,Turing.step,j,if_true]
            · simpa only [Turing.advance,Turing.step,j,if_true] using h.1
            · simp [Turing.advance,Turing.step,j,stack,o]
            · simpa [Turing.advance,Turing.step,j,stack] using h.2
            · change n+(l+1)=B+r
              omega

theorem localQuery (a : passes p u) (b : m%5≠0) (f : m ∣ u.radix) (q : Small u m B)
    (s : c.state=t.state) (i : c.head=t.head)
    (w : Share (B+1) c.west t.west) (e : Share (B+1) c.east t.east) (time : Nat) :
    HaltsBy p c time ↔ HaltsBy p t time := by
  let mid : Config σ := ⟨t.state,t.head,t.west,c.east⟩
  exact (Path.window (t:=mid) a b f q (.stop c) true s i rfl w rfl time).trans
    (Path.window (t:=t) a b f q (.stop mid) false rfl rfl rfl e rfl time)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo
