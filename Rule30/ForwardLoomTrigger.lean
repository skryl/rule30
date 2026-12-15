import Rule30.ForwardLoomStation

/-!
A sender with two independent controls, one active low. Its first
output is exactly their disjunction after six ticks. Either input
can launch the same signal. Both controls may change together.
-/
namespace Rule30.ForwardLoom.Corridor

/-- Only the two ordinary data bits can vary through site p+1.
The rest of the eastern continuation plays no role. -/
structure Sender (x : Row) (p : Int) (a b : Bool) : Prop where
  west : ∀ i<p-3, x i=wall (p+70) i
  low : x (p-3)=(!a)
  one : x (p-2)=true
  two : x (p-1)=true
  high : x p=b
  last : x (p+1)=false

private def stencil (a b c d : Bool) : Row := fun i =>
  if i< -3 then base (i-70)
  else if i= -3 then !a
  else if i<0 then true
  else if i=0 then b
  else if i=1 then false
  else if i=2 then c else d

private theorem collide : ∀ a b c d : Bool, ∀ i : Fin 7,
    run (stencil a b c d) 6 (↑i.val-9) =
      (if i.val=6 then (a || b) else base (↑i.val-9-67)) := by
  decide +kernel

variable {x : Row} {p : Int} {a b : Bool}

theorem Sender.merge (h : Sender x p a b) (i : Int) (hi : i≤p-3) :
    run x 6 i=(if i=p-3 then (a || b) else wall (p+67) i) := by
  by_cases far : i<p-9
  · have eq : run x 6 i=run (wall (p+70)) 6 i :=
      light_cone (fun u _ hu => h.west u (by omega))
    rw [if_neg (by omega),eq,travel,wall,wall]
    apply period
    omega
  let c := x (p+2)
  let d := x (p+3)
  have ext (u : Int) (hu : u≤p+3) : x u=stencil a b c d (u-p) := by
    rw [stencil]
    split
    · rw [h.west _ (by omega),wall,show u-(p+70)=u-p-70 by omega]
    split
    · rw [show u=p-3 by omega,h.low]
    split
    · rcases (show u=p-2 ∨ u=p-1 by omega) with rfl|rfl
      · exact h.one
      exact h.two
    split
    · rw [show u=p by omega,h.high]
    split
    · rw [show u=p+1 by omega,h.last]
    split
    · rw [show u=p+2 by omega]
    rw [show u=p+3 by omega]
  have eq : run x 6 i=run (fun u => stencil a b c d (u-p)) 6 i :=
    light_cone (fun u _ hu => ext u (by omega))
  rw [eq,translate]
  have q := collide a b c d ⟨(i-p+9).toNat,by omega⟩
  dsimp only at q
  rw [show (↑(i-p+9).toNat:Int)-9=i-p by omega,show i-p-67=i-(p+67) by omega] at q
  rw [q,wall]
  split <;> split <;> first | rfl | omega

private def midway (b : Bool) : Row := fun i =>
  if i<0 then base (i-70) else if i=0 then true else b

private theorem align : ∀ b : Bool, ∀ i : Fin 2,
    run (midway b) 3 (↑i.val-3)=
      (if i.val=1 then true else base (↑i.val-1)) := by
  decide +kernel

private theorem launch (west : ∀ i<p, x i=wall (p+70) i) (change : x p=true) :
    Pulse (run x 3) (p-2) := by
  have near (i : Int) (lo : p-3≤i) (hi : i≤p-2) :
      run x 3 i=(if i=p-2 then true else wall (p-2) i) := by
    let b := x (p+1)
    have ext (u : Int) (hu : u≤p+1) : x u=midway b (u-p) := by
      rw [midway]
      split
      · rw [west _ (by omega),wall,show u-(p+70)=u-p-70 by omega]
      split
      · rw [show u=p by omega,change]
      rw [show u=p+1 by omega]
    have eq : run x 3 i=run (fun u => midway b (u-p)) 3 i :=
      light_cone (fun u _ hu => ext u (by omega))
    rw [eq,translate]
    have q := align b ⟨(i-p+3).toNat,by omega⟩
    dsimp only at q
    rw [show (↑(i-p+3).toNat:Int)-3=i-p by omega,
      show (↑(i-p+3).toNat:Int)-1=i-(p-2) by omega] at q
    rw [q,wall]
    split <;> split <;> first | rfl | omega
  constructor
  · intro i hi
    by_cases lo : p-3≤i
    · rw [near i lo (by omega),if_neg (by omega)]
    have e : run x 3 i=run (wall (p+70)) 3 i :=
      light_cone (fun u _ hu => west u (by omega))
    rw [e,travel,wall,wall]
    apply period
    omega
  rw [near (p-2) (by omega) (by omega),if_pos rfl]

theorem Sender.send (h : Sender x p a b) (e : (a || b)=true) :
    Pulse (run x 9) (p-5) := by
  rw [show 9=6+3 by decide,run_add,show p-5=p-3-2 by omega]
  apply launch
  · intro i hi
    rw [h.merge i (by omega),if_neg (by omega),show p-3+70=p+67 by omega]
  rw [h.merge _ (by omega),if_pos rfl,e]

def port (m k : Nat) : Int := 141*(↑m+↑k)+71

def date (m k : Nat) := 282*(m+k)+141

theorem Sender.alarm {m k : Nat} (h : Sender x (port m k) a b)
    (e : (a || b)=true) : Both x (date m k) := by
  have q := h.send e
  let n := 47*(m+k)+22
  have p : port m k-5-3*↑n=0 := by dsimp [port,n];omega
  have d : date m k=9+6*n := by dsimp [date,n];omega
  apply report (by omega) (by dsimp [date];omega)
  · intro s hs i hi
    by_cases lo : s<9
    · have eq : run x s i=run (wall (port m k+70)) s i := by
        apply light_cone
        intro u _ hu
        apply h.west
        dsimp [port]
        omega
      rw [eq,travel,wall,wall]
      apply period
      dsimp [port]
      omega
    rw [show s=9+(s-9) by omega,run_add,
      q.before n (s-9) (by omega) _ (by omega),wall,wall]
    apply period
    dsimp [port]
    omega
  rw [d,run_add,←p]
  exact q.flight n

end Rule30.ForwardLoom.Corridor
