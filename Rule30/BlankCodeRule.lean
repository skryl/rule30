import Rule30.BlankCodeBasic

/-!
From two-word closure to a left-permutive elementary rule. Read the
last 1 of a tile. Only the very western end of the light cone can
see a 1 of the tile two sites of influence away. That bit always
passes through by XOR.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

abbrev Gate := Bool → Bool → Bool

def update (g : Gate) (x : Row) : Row :=
  fun j => x (j-1) ^^ g (x j) (x (j+1))

def trial (a c : Bool) : Row :=
  fun j => if j=0 then a else if j=1 then c else false

def gate (m : Nat) (w : Row) (d : Int) : Gate :=
  fun a c => run (code m w (trial a c)) m d

theorem corner (i : Int)
    (h : ∀ j, i-↑t<j → j≤i+↑t → x j=y j) :
    run x t i = (x (i-↑t) ^^ y (i-↑t) ^^ run y t i) := by
  induction t generalizing i with
  | zero => simp [run,Bool.xor_assoc]
  | succ t ih =>
    have p : run x t i=run y t i := light_cone fun j u v => h j (by omega) (by omega)
    have q : run x t (i+1)=run y t (i+1) := light_cone fun j u v => h j (by omega) (by omega)
    rw [run,run,step,step,localRule,localRule,p,q,ih (i-1) (fun j u v => h j (by omega) (by omega)),
      show i-1-↑t=i-↑(t+1) by omega]
    simp only [Bool.xor_assoc]

theorem Last.control (e : Last m w d) (x : Row) :
    run (code m w x) m d = (x (-1) ^^ gate m w d (x 0) (x 1)) := by
  have l := e.lo
  have r := e.hi
  let y := trial (x 0) (x 1)
  have off (i : Int) (a : d-↑m<i) (c : i≤d+↑m) : code m w x i=code m w y i := by
    by_cases u : i<0
    · rw [show i=(-1:Int)*↑m+(i+↑m) by omega,place w x _ (by omega) (by omega),
        place w y _ (by omega) (by omega),e.off _ (by omega) (by omega)]
      simp
    by_cases v : i<↑m
    · rw [code,code,Int.ediv_eq_zero_of_lt (by omega) v]
      simp [y,trial]
    · rw [show i=(1:Int)*↑m+(i-↑m) by omega,place w x _ (by omega) (by omega),
        place w y _ (by omega) (by omega)]
      simp [y,trial]
  rw [corner d off,show d-↑m=(-1:Int)*↑m+d by omega,place w x _ l r,place w y _ l r,e.on]
  simp [y,trial,gate]

theorem Last.output (e : Last m w d) (c : Closed m w) (x : Row) :
    run (code m w x) m = code m w (update (gate m w d) x) := by
  obtain ⟨y,h⟩ := c x
  have eq : y=update (gate m w d) x := by
    funext j
    have p := congrFun h (j*↑m+d)
    have u := e.lo
    have v := e.hi
    rw [place w y _ u v,e.on,Bool.and_true,Int.add_comm,shift_run w x (by omega),
      e.control] at p
    rw [←p,update,Int.zero_add,show -1+j=j-1 by omega,Int.add_comm 1 j]
  rwa [←eq]

def uniform (b : Bool) : Row := fun _ => b

theorem blank (t : Nat) : run (uniform false) t = uniform false := by
  induction t with
  | zero => rfl
  | succ t ih => rw [run,ih];rfl

theorem empty (m : Nat) (w : Row) : code m w (uniform false) = uniform false := rfl

theorem low (m : Nat) (w : Row) (d : Int) : gate m w d false false = false := by
  have e : trial false false=uniform false := by funext j;simp [uniform,trial]
  rw [gate,e,empty,blank];rfl

theorem high (f : First m w b) (e : Last m w d) (c : Closed m w) :
    gate m w d false true = true := by
  let x := trial false true
  have s : Center.Edge x 1 := by
    refine ⟨rfl,fun j l => ?_⟩
    simp [x,trial,show j≠1 by omega]
  have p := ((f.edge s).after m).1
  rw [e.output c,show 1*(m:Int)+b-↑m=0*↑m+b by omega,place _ _ _ f.lo f.hi,f.on,
      Bool.and_true,update] at p
  simpa [x,trial] using p

end Rule30.BlankCode
