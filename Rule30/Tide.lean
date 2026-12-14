import Rule30.TideAlarm

/-!
Finite input, a whole-row simulation of the shortening word machine
and a fixed two-site crossing alarm. A gate and an alarm for this
machine do not supply a universal program.
-/
namespace Rule30.Tide

def split : List Bool → Nat × List Bool
  | [] => (0,[])
  | true::w => (0,w)
  | false::w =>
    let v := split w
    (v.1+1,v.2)

def input (n : Nat) (w : List Bool) := List.replicate n false ++ true::w

theorem parse (n : Nat) (w : List Bool) : split (input n w)=(n,w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show input (n+1) w=false::input n w by simp [input,List.replicate_succ],split,ih]

def start (w : List Bool) := Board.install (1+↑(split w).1) (split w).2

theorem positive (w : List Bool) : 0<(start w).left := by
  change 0<1+(↑(split w).1 : Int)
  omega

def encoding : Encoding where
  left := ⟨List.ofFn (fun k : Fin 21 => substrate 0 (-↑k.val)),by simp⟩
  right := ⟨[false],by decide⟩
  start _ := 1
  data w := List.ofFn (fun k : Fin (start w).right.toNat => (start w).x (1+↑k.val))

theorem home (w : List Bool) : encoding.row w=(start w).x := by
  have p := positive w
  funext i
  rw [Encoding.row]
  change (if i<1 then _ else _) = _
  split
  next h =>
    rw [(start w).west i (by omega)]
    simp only [encoding,Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    unfold substrate phase
    congr 1
    omega
  next h =>
    dsimp only
    split
    next l =>
      simp only [encoding,List.get_eq_getElem,List.getElem_ofFn]
      congr 1
      omega
    next l =>
      have u : (start w).right<i := by
        simp only [encoding,List.length_ofFn] at l
        have := (start w).bound
        omega
      rw [(start w).blank i u]
      simp [encoding,Period.read]

def initial (w : List Bool) := (start w).view 0

theorem execute (w : List Bool) (n : Nat) :
    run (encoding.row w) n = (iterateSource State.advance (initial w) n).row := by
  rw [home,initial,Board.full,run]

theorem detection (w : List Bool) :
    Halts State.advance done (initial w) ↔ ∃ t, alarm (run (encoding.row w) t)=true := by
  rw [home]
  exact (start w).exactAlarm (by rw [start,Board.start];omega)

end Rule30.Tide
