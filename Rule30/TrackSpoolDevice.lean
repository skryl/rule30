import Rule30.TrackSpoolDelimiter

/-! A uniform external readout for the configurable-depth family.
It takes the current physical row, depth, pass index and a finite
budget of guard probes. On every legal run the probe terminates at
exactly the first marker, independently of all tape letter values. -/
namespace Rule30.TrackSpool.Depth
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
set_option Elab.async false

def probe (x : Row) (d t fuel : Nat) := (List.range fuel).find? (flag x d 252 t)
def decode (x : Row) (d k : Nat) (y : Bool) (fuel : Nat) :=
  (probe x d (clock d k y) fuel).map (read x d k y 252)

theorem widthRead (d : Nat) (bs : Word) (t : Nat) (p : t≤horizon d)
    (u : t%5=0) (fuel : Nat) :
    probe (run ((encoding d).row bs) t) d t fuel=if bs.length<fuel then some bs.length else none := by
  rw [installedCode]
  induction fuel with
  | zero => simp [probe]
  | succ k ih =>
    rw [probe,List.range_succ,List.find?_append,←probe,ih]
    rcases Nat.lt_trichotomy k bs.length with h|h|h
    · rw [if_neg (by omega),if_neg (by omega)]
      have a := endGuard d 252 bs (Nat.le_of_lt h) p u
      simp [a,Nat.ne_of_lt h]
    · subst k
      rw [if_neg (by omega),if_pos (by omega)]
      have a := endGuard d 252 bs (Nat.le_refl _) p u
      simp [a]
    rw [if_pos h,if_pos (by omega)]
    rfl

theorem emptyRead (d k : Nat) (y : Bool) :
    read (run (tagged d 252 []) (clock d k y)) d k y 252 0=
      Code.epoch (source d []) (2*k+y.toNat) := by
  have e : ∀ i : Int,253<i → tagged d 252 [] i=Pulse.base 252 i := by
    intro i a
    rw [tagged,if_neg (by simp [center];omega),install]
  have g := Front.five (boundary (live d k) y)
  have h : run (tagged d 252 []) (clock d k y) (phaseAt 252 (live d k) y)=true := by
    unfold phaseAt Front.base clock date
    rw [Window.downstream e _ _ (by omega),Pulse.travel,Pulse.base,decide_eq_true (by omega)]
  rw [read,h,show source d []=Lanes.source [] from rfl,Lanes.blank]
  rfl

theorem exactRead (bs : Word) (d k : Nat) (y : Bool) (l : k≤d+1) (fuel : Nat) :
    decode (run ((encoding d).row bs) (clock d k y)) d k y fuel=
      if bs.length<fuel then some (iterateSource CTS.next (source d bs)
        (Code.elapsed (source d bs) (2*k+y.toNat))) else none := by
  rw [decode,widthRead d bs (clock d k y) (timeBound d k l y) (Front.five (boundary (live d k) y)),Code.source]
  split
  · rw [installedCode]
    apply congrArg some
    by_cases h : bs=[]
    · subst bs;exact emptyRead _ _ _
    exact showAll (safe _ _ _) h l y
  rfl

theorem pass (bs : Word) (d e fuel : Nat) (l : e≤2*d+3) :
    let k := e/2
    let y := decide (e%2=1)
    decode (run ((encoding d).row bs) (clock d k y)) d k y fuel=
      if bs.length<fuel then some (iterateSource CTS.next (source d bs)
        (Code.elapsed (source d bs) e)) else none := by
  dsimp only
  rw [exactRead _ d (e/2) _ (by omega)]
  have u : 2*(e/2)+(decide (e%2=1)).toNat=e := by
    by_cases p : e%2=1
    · rw [decide_eq_true p,Bool.toNat_true];omega
    rw [decide_eq_false p,Bool.toNat_false];omega
  rw [u]

theorem siteBit (d : Nat) (bs : Word) (i : Nat) (l : i<bs.length) :
    (encoding d).row bs (center d 252 i-2)=bs[i] := by
  have h := safe d 252 bs i bs[i] (List.getElem?_eq_getElem l)
  have t := tall d
  rw [installedCode,h _ (by omega) (by omega),Front.initial,Window.setAt,if_pos rfl]

theorem injective (d : Nat) {u v : Word} (e : (encoding d).row u=(encoding d).row v) : u=v := by
  let fuel := u.length+v.length+1
  have a := widthRead d u 0 (Nat.zero_le _) (by decide) fuel
  have b := widthRead d v 0 (Nat.zero_le _) (by decide) fuel
  rw [e,b,if_pos (show v.length<fuel by unfold fuel;omega),
    if_pos (show u.length<fuel by unfold fuel;omega),Option.some.injEq] at a
  apply List.ext_getElem?
  intro i
  by_cases q : i<u.length
  · rw [List.getElem?_eq_getElem q,List.getElem?_eq_getElem (show i<v.length by omega),
      ←siteBit d u i q,e,siteBit]
  rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]

end Rule30.TrackSpool.Depth
