import Rule30.BobbinRelayRailTwinStageReturn

/-!
One generated raw cell selects the next counter. Both possible register
values and both settings of the diagnostic contact give the same suffix.
The unmodified result has the two-stage profile at twelve forward ticks.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Signal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def bits (a : Bool) : Nat := 0x44895dcdf6 ^^^ (a.toNat <<< 23)
def wire (a v : Bool) : Nat := (bits a <<< 2) + 2 + v.toNat
def strip (a : Bool) (s : Tape) := Rec.concat (bits a).testBit 44 (Repeat.unscan before s)
def stock (a : Bool) (s : Tape) :=
  Rec.concat (Nat.testBit 1) 2 (fill hot (strip a s))

variable {x s : Tape} {n i : Nat} {a : Bool}

theorem tap (h : At x n (Short.line i)) (e : drop x n=stock a s) :
    scan x n=(i != 0) ∧ scan x (n+1)=true ∧ drop (scan x) (n+2)=strip a s := by
  have f : state x n=(if i=0 then hot else cold) := by
    cases i with
    | zero => exact (List.cons.inj h).1
    | succ i => exact (List.cons.inj (Short.extra h).1).1
  have d := handover x n
  rw [f,e] at d
  have l := congrFun d 0
  have r := congrFun d 1
  have u : state x (n+2)=hot := by
    rw [along,f,e]
    split <;> rfl
  refine ⟨?_,?_,?_⟩
  · cases i <;> exact l
  · split at r <;> exact r
  rw [handover,u,Rec.split,e,stock,Rec.tail,Rail.unpack]

theorem setting (h : At x n (Short.line i)) (e : drop x n=stock a s) (v : Bool) :
    let y := replace (scan x) n v
    Window y n 46 (wire a v).testBit ∧ drop y (n+46)=Repeat.unscan before s := by
  obtain ⟨_,g,r⟩ := tap h e
  have t : drop (replace (scan x) n v) (n+2)=strip a s := by
    funext j
    rw [drop,replace,if_neg (by omega)]
    exact congrFun r j
  dsimp only
  refine ⟨?_,?_⟩
  · intro j hj
    match j with
    | 0 => rw [replace,if_pos (Nat.add_zero _)];cases v <;> cases a <;> rfl
    | 1 => rw [replace,if_neg (by omega),g];cases v <;> cases a <;> rfl
    | j+2 =>
      rw [show n+(j+2)=n+2+j by omega]
      change drop (replace (scan x) n v) (n+2) j=_
      rw [t,strip,Rec.concat,if_pos (by omega)]
      have u (a v : Bool) (j : Fin 44) :
          (bits a).testBit j.val=(wire a v).testBit (j.val+2) := by decide +revert +kernel
      exact u a v ⟨j,by omega⟩
  rw [show n+46=n+2+44 by omega,Rec.split,t,strip,Rec.tail]

def inlet (z : Bool) := if z then Short.mark.drop 1 else pulse.drop 1

theorem prior (h : At x n (Short.line i)) (v : Bool) :
    At (replace (scan x) n v) n (inlet (i==0)) := by
  have g : At (scan x) n (inlet (i==0)) := by
    cases i with
    | zero => exact (List.cons.inj h).2
    | succ i => exact (List.cons.inj (Short.extra h).1).2
  have same : ∀j<n,replace (scan x) n v j=scan x j := by
    intro j hj;rw [replace,if_neg (by omega)]
  rw [At,Profile.launch same,←Profile.launch (x:=scan x) (n:=n) (fun _ _ => rfl)]
  exact g

theorem route {z v : Bool} (h : At x n (inlet z))
    (w : Window x n 46 (wire a v).testBit) : At x (n+46) (Stage.tail (!v)) := by
  cases v
  · have r := (At.take (a:=(inlet z).take 10) (b:=(inlet z).drop 10)
      (by rw [List.take_append_drop];exact h)).1
    have l : ((inlet z).take 10).length=10 := by cases z <;> rfl
    unfold At at r;rw [l] at r
    apply (w.sweep r).trans
    cases z <;> cases a <;> decide +kernel
  · have r := (At.take (a:=(inlet z).take 5) (b:=(inlet z).drop 5)
      (by rw [List.take_append_drop];exact h)).1
    have l : ((inlet z).take 5).length=5 := by cases z <;> rfl
    unfold At at r;rw [l] at r
    apply (w.sweep r).trans
    cases z <;> cases a <;> decide +kernel

theorem light {v : Bool} (w : Window x n 46 (wire a v).testBit) :
    Future x (n+46) (before.reverse++marker a) := by
  have l : Live.fits 44 (wire a v) (before.reverse++marker a)=true := by
    cases a <;> cases v <;> decide +kernel
  have p := Live.fits_ok (x:=(wire a v).testBit) (by intro i _;rw [Nat.zero_add]) l
  rw [Future,Boundary.output w (by cases a <;> decide)]
  exact p

theorem force (h : At x n (Short.line i)) (e : drop x n=stock a s) (v : Bool) :
    let y := replace (scan x) n v
    Pair (steps y 13) (n+46) (marker a) (rear (!v)) 0 0 ∧
    drop (steps y 13) (n+46)=s := by
  obtain ⟨w,d⟩ := setting h e v
  obtain ⟨u,t⟩ := Live.split (light w)
  have g := u.extend (b:=Stage.tail (!v)) (by rw [reverse_cancel];exact route (prior h v) w)
  have q := (At.take (a:=pulse.take 4) (b:=before.drop 4) u).1
  refine ⟨⟨⟨rfl,q,rfl,t⟩,g⟩,?_⟩
  change trace (steps (replace (scan x) n v) 13) (n+46) 13=before at u
  rw [Repeat.before,u,d,Repeat.packed]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Signal
