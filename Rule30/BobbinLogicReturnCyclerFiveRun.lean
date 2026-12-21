import Rule30.BobbinLogicReturnCyclerFivePort

/-!
Repeated five-way reads on the original source. A single initial
control must work for every sequence of legal digits, every register
size and every continuation tested to the specified finite precision.
The digit is visible in the first write phase of each instruction.
-/

namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Five
open Branch (Same)
open Action (act below)
set_option Elab.async false
set_option maxRecDepth 18000

def board (c : Tape) (n : Nat) : State := ⟨4,store n++c⟩
def tape (c : Tape) (n : Nat) := Energy.literal 4 (store n++c)
def put (r : Digit) : Digit := key r+1

theorem injective {r s : Digit} (h : put r=put s) : r=s :=
  (show ∀i j : Digit,put i=put j → i=j by decide) _ _ h

theorem step {c : Tape} {r : Digit} {a : Nat}
    (p : act c (signal r a)=exit r a) (x : Nat) :
    (turn (board c (25*x+r.val))).write=put r ∧
    turns (board c (25*x+r.val)) (cost a)=board (below c (signal r a)) (a*x) := by
  have g := arithmetic r a x
  obtain ⟨d,_,_,f,_,y⟩ := ports r a
  have e : act (store (25*x+r.val)++c) (input r a)=exit r a := by
    rw [Action.append,g.1,p]
  have t := Scale.closes (p:=4) (q:=4) (i:=input r a) (a:=store (25*x+r.val)++c)
    (by rw [e,f])
  rw [Action.below.product,g.2,g.1,d] at t
  refine ⟨?_,t⟩
  have h : input r a=4::(input r a).tail :=
    by rw [input,(headers r).2.2.1]; rfl
  rw [h,act,y] at e
  exact (List.cons.inj e).1

variable {σ : Type}
variable (a : σ → Digit → Nat) (f : σ → Digit → σ) (v : σ → Tape) (m : σ → Nat)

def Drives : Nat → σ → Tape → Prop
  | 0,s,c => Same (m s) c (v s)
  | k+1,s,c => ∀r, act c (signal r (a s r))=exit r (a s r) ∧
      Drives k (f s r) (below c (signal r (a s r)))

theorem prepare (k : Nat) (s : σ) :
    ∃ n c, ∀ c', Same n c' c → Drives a f v m k s c' := by
  induction k generalizing s with
  | zero => exact ⟨m s,v s,fun _ h => h⟩
  | succ k ih =>
    let t r := Classical.choose (ih (f s r))
    have child r := Classical.choose_spec (ih (f s r))
    let u r := Classical.choose (child r)
    have runs r := Classical.choose_spec (child r)
    obtain ⟨c,h⟩ := control (a s) t u
    obtain ⟨n,l⟩ := Uniform.Reach.common (fun r => (signal r (a s r)).length+t r)
    refine ⟨n,c,fun c' e => ?_⟩
    rw [Drives]
    intro r
    have z := (h r).transfer e (l r)
    exact ⟨z.1,runs r _ z.2⟩

theorem existsControl (k : Nat) (s : σ) : ∃ c, Drives a f v m k s c := by
  obtain ⟨_,c,h⟩ := prepare a f v m k s
  exact ⟨c,h _ (fun _ _ => rfl)⟩

/-- Paths use a base-25 population. Only the five low digits 0 to
4 are admitted, and later legal digits may depend on earlier results. -/
inductive Walk : σ → Nat → List Digit → σ → Nat → Nat → Prop
  | stop (s : σ) (n : Nat) : Walk s n [] s n 0
  | next {s u : σ} {x y t : Nat} {r : Digit} {rs : List Digit}
      (h : Walk (f s r) (a s r*x) rs u y t) :
      Walk s (25*x+r.val) (r::rs) u y (cost (a s r)+t)

variable {a f v m}
variable {c : Tape} {s u : σ} {n y t k : Nat} {rs : List Digit}

theorem execute (g : Drives a f v m k s c) (h : Walk a f s n rs u y t)
    (l : rs.length≤k) :
    ∃ d, turns (board c n) t=board d y ∧ Drives a f v m (k-rs.length) u d := by
  induction h generalizing k c with
  | stop s n => exact ⟨c,rfl,g⟩
  | @next s u x y t r rs h ih =>
    rw [List.length_cons] at l ⊢
    cases k with
    | zero => omega
    | succ k =>
      rw [Drives] at g
      obtain ⟨p,q⟩ := g r
      rw [turns.add,(step p x).2,Nat.succ_sub_succ_eq_sub]
      exact ih q (by omega)

theorem checkpoint (g : Drives a f v m k s c) (h : Walk a f s n rs u y t)
    (l : rs.length≤k) :
    let w := tape c n
    ∃ d, Fifo.read w (stamp w t)=board d y ∧ Drives a f v m (k-rs.length) u d := by
  dsimp only
  rw [Fifo.exact,tape,Energy.install]
  exact execute g h l

theorem nextDigit {x : Nat} {r : Digit}
    (g : Drives a f v m k s c) (h : Walk a f s n rs u (25*x+r.val) t)
    (l : rs.length<k) :
    let w := tape c n
    (Fifo.read w (stamp w (t+1))).write=put r := by
  obtain ⟨d,e,j⟩ := execute g h (Nat.le_of_lt l)
  rw [show k-rs.length=(k-rs.length-1)+1 from by omega,Drives] at j
  dsimp only
  rw [Fifo.exact,tape,Energy.install,turns]
  change (turn (turns (board c n) t)).write=put r
  rw [e]
  exact (step (j r).1 x).1

theorem terminal (g : Drives a f v m k s c) (h : Walk a f s n rs u y t)
    (l : rs.length=k) :
    let w := tape c n
    ∃ d, Fifo.read w (stamp w t)=board d y ∧ Same (m u) d (v u) := by
  obtain ⟨d,e,j⟩ := checkpoint g h (Nat.le_of_eq l)
  rw [l,Nat.sub_self,Drives] at j
  exact ⟨d,e,j⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Five
