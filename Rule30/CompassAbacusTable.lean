import Rule30.CompassAbacusMachine

/-!
Four phase slots per instruction and six laps per period. The last
instruction column is unused. A stop tail spends its final bit there.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Abacus

abbrev Word := List Bool

def zeros (n : Nat) := List.replicate n false

def copies (w : Word) : Nat → Word
  | 0 => []
  | n+1 => copies w n ++ w

theorem combine (w : Word) (n r : Nat) :
    copies w (n+r)=copies w n++copies w r := by
  induction r with
  | zero => simp [copies]
  | succ r ih => rw [←Nat.add_assoc,copies,ih,List.append_assoc];rfl

theorem span (w : Word) (n : Nat) : (copies w n).length=n*w.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [copies,List.length_append,ih,Nat.succ_mul]

def width (p : Program) := p.length+2
def lap (p : Program) := 4*width p
def period (p : Program) := 6*lap p
def field (p : Program) (c r : Nat) := 4*(c+width p*r)
def phase (p : Program) (i r : Nat) := field p (index p i) r

theorem period_pos (p : Program) : 0<period p := by
  unfold period lap width;omega

theorem lap_min (p : Program) : 8≤lap p := by unfold lap width;omega

theorem room (p : Program) (i r : Nat) (h : r<6) :
    phase p i r+8≤period p := by
  have f := Nat.mul_le_mul_left (width p) (show r≤5 by omega)
  unfold phase field index period lap
  unfold width at *
  omega

def datum (p : Program) : Word := false::true::zeros (lap p-2)
def ender : Word := [true,false]
def payload (p : Program) : Word := true::zeros (period p-1)
def dest (p : Program) (i r : Nat) := phase p ((fetch p i).branch r) 0

def guard (p : Program) (i r : Nat) : Word :=
  false::true::zeros (period p+dest p i r-(phase p i r+4))

def fuse (p : Program) (i r : Nat) : Word :=
  zeros (period p-(phase p i r+3))++[true]

def trailer (p : Program) (i r : Nat) : Word :=
  if fetch p i=.stop then fuse p i r else guard p i r

def rule (p : Program) (i r : Nat) : Nat → Word
  | 0 => trailer p i r
  | 1 => copies (payload p) ((fetch p i).digit r)
  | 2 => copies (datum p) ((fetch p i).factor r)
  | _ => copies (datum p) ((fetch p i).residual r) ++ ender

def table (p : Program) (x : Nat) : Word :=
  let i := x/4 % width p
  if i≤p.length then rule p i (x/4/width p) (x%4) else []

def compile (p : Program) : CTS.Program :=
  ⟨period p,period_pos p,fun i => table p i.val⟩

theorem lookup (p : Program) (i r k : Nat) (hi : i<width p) (hk : k<4) :
    table p (field p i r+k)=(if i≤p.length then rule p i r k else []) := by
  have f : (field p i r+k)/4=i+width p*r := by
    rw [field,Nat.add_comm,Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt hk,Nat.zero_add]
  have g : (field p i r+k)%4=k := by
    rw [field,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hk]
  unfold table
  dsimp only
  rw [f,g,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
    Nat.add_mul_div_left _ _ (by unfold width;omega),Nat.div_eq_of_lt hi,Nat.zero_add]

theorem phaseFixed (p : Program) (i r : Nat) :
    phase p (index p i) r=phase p i r := by simp [phase,index,Nat.min_assoc]

theorem address (p : Program) (i r k : Nat) (hk : k<4) :
    table p (phase p i r+k)=rule p i r k := by
  have f : index p i≤p.length := Nat.min_le_right _ _
  rw [phase,lookup _ _ _ _ (by unfold width;omega) hk,if_pos f]
  match k with
  | 0 => simp only [rule,trailer,fuse,guard,dest,phaseFixed,atIndex]
  | 1 => simp only [rule,atIndex]
  | 2 => simp only [rule,atIndex]
  | k+3 => simp only [rule,atIndex]

theorem reserved (p : Program) : table p (period p-1)=[] := by
  rw [show period p-1=field p (p.length+1) 5+3 by
    unfold period field lap width;omega,
    lookup _ _ _ _ (by unfold width;omega) (by decide),if_neg (by omega)]

end Rule30.Rotor.Front.Pair.Compass.Abacus
