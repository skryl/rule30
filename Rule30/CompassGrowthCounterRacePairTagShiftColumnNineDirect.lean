import Rule30.CompassGrowthCounterRacePairTagShiftColumnNineOptimal

/-!
Start both filters on the same row and feed every sample into
each one. There is no delayed start of the slower register.
Its first three full windows all report idle. This includes
edits as early as the very first pair.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Column

def direct (slow : Bool) (v : Nat) : Token :=
  let b := !v.testBit (5-offset slow)
  match mode slow v with
  | 1 => .firstRead b
  | 2 => .secondRead b
  | 3 => .empty
  | _ => .idle

def want (slow : Bool) (w : Tape) (t : Nat) :=
  if t<offset slow then Token.idle else expected w (t-offset slow)

variable {t n k : Nat} {r : Nat → Row} {w : Way} {T : Nat}

theorem actual (slow : Bool) (f : Signal) (t : Nat) :
    direct slow (nine f (t+offset slow))=token slow f t := by
  rfl

theorem startup (a : ∀u,89≤u → u≤91 → normal (column r) u)
    {slow : Bool} (l : t<offset slow) :
    direct slow (nine (warm92 r) t)=.idle := by
  cases slow with
  | false => contradiction
  | true =>
    change t<3 at l
    have b := (a (89+t) (by omega) (by omega)).2
    have g : beat (89+t)=0 := by unfold beat;split <;> first | omega | split <;> omega
    rw [g,pulseAt,offset,if_pos rfl] at b
    have e : nine (warm92 r) t=nine (column r) (89+t+3) := by
      apply nine_equal
      intro j _
      rw [warm92];congr 1;omega
    rw [direct,e]
    rw [b]

theorem starts_steady (h : Steady (column r) T w)
    {slow : Bool} (l : t<offset slow) :
    direct slow (nine (warm92 r) t)=.idle :=
  startup (fun u _ _ => h.both u) l

theorem starts_low (h : k≤n) {slow : Bool} (l : t<offset slow) :
    direct slow (nine (warm92 (remove n k)) t)=.idle :=
  startup (fun _ _ e => nine_low h (by unfold fastStart Scan.Early.endAt amount;omega)) l

theorem all_finite (slow : Bool) (l : t≤close n+offset slow) :
    direct slow (nine (earlier (finite n)) t)=want slow (finite n) t := by
  rw [want]
  split
  · rename_i h
    rw [earlier,finite_row]
    exact startup (fun _ _ e => nine_dry (by unfold fastStart Scan.Early.endAt amount;omega)) h
  rename_i h
  have p := nine_terminates (n:=n) (t:=t-offset slow) (by omega) slow
  rw [←actual,Nat.sub_add_cancel (by omega)] at p
  exact p

theorem all_live (h : k≤n) (slow : Bool) (t : Nat) :
    direct slow (nine (earlier (extra n k)) t)=want slow (extra n k) t := by
  rw [want]
  split
  · rename_i l
    rw [earlier,extra_row h]
    exact starts_steady (stable_mark h) l
  rename_i l
  have p := nine_continues h slow (t-offset slow)
  rw [←actual,Nat.sub_add_cancel (by omega)] at p
  exact p

end Column

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
