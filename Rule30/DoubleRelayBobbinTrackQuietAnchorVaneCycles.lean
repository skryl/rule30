import Rule30.DoubleRelayBobbinTrackQuietAnchorVaneLive

/-! Each complete high-tap word determines the active data.
At each full-period restart, the following single update is
the full-degree carry test. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Vane
open HiddenTile.Ivy.Fifo (Word)
open Watched.Control.Motion.Vault.Ray (Report walk)
open Counter (tap)
open HeadBeacon (status)
set_option Elab.async false
open Watched.Control
open Watched.Control.Motion.Vault.Ray (readout letter walked)
open Watched.Control.FeedRail renaming shift → railShift
open Fork (source budget due tip)

def series (x : Row) (k s : Nat) (j : Int) : Word :=
  List.ofFn fun i : Fin (2^k) => run x (s+i.val) (j-↑(s+i.val:Nat))

variable (u : Word) (b : Bool) (n d : Nat)
local notation "H" => position u
local notation "I" => high n d
local notation "S" => source n d
local notation "X" => data u b n
local notation "Z" => install u b n d
local notation "M" => u.length
local notation "P" => slide u n d
local notation "W" => roll u b

theorem serial {s : Nat} (l : s+2^M≤n+1) :
    HeadBeacon.recover M (series Z M s I)=Fanout.observe W s := by
  have a : M<List.length W := by rw [length];omega
  have r : series Z M s I=HeadBeacon.series W (fun _ => false) (s+1) M := by
    unfold series HeadBeacon.series
    apply congrArg List.ofFn
    funext i
    have f := i.isLt
    rw [raw _ _ _ _ (by omega),HeadBeacon.action _ _ _ _ a,
      show s+1+i.val=s+i.val+1 by omega,HeadBeacon.input _ _ _ _ a,
      send,HeadBeacon.statusAt _ _ _ a]
  rw [r,HeadBeacon.reader _ _ _ _ a,←length u b,←Fanout.length W s,List.take_length]

theorem recovered {s : Nat} (l : s+2^M≤n+1) :
    Fanout.decodeLeft s (HeadBeacon.recover M (series Z M s I))=W := by
  rw [serial _ _ _ _ l,Fanout.recoverLeft]

theorem cycles {s : Nat} (p : 2^(M+1) ∣ s) (l : s+2^M≤n+1) :
    HeadBeacon.recover M (series Z M s I)=W := by
  rw [serial _ _ _ _ l,Fanout.return_word _ _ (by rwa [length])]

theorem pulse {s : Nat} (p : 2^(M+1) ∣ s) :
    send u b (s+1)=(b ^^ HeadBeacon.carry u) := by
  rw [←HeadBeacon.lastBit,HeadBeacon.key,show (u++[b]).length-1=M by simp,send,status,
    ←Fanout.compose,Fanout.return_word W s (by rwa [length])]
  rfl

theorem answer {s : Nat} (p : 2^(M+1) ∣ s) :
    Watched.alarm.eventually (install u b (s+1) d) ↔ (b ^^ HeadBeacon.carry u)=true := by
  rw [verdict,pulse _ _ p]

theorem causal {s : Nat} (p : 2^(M+1) ∣ s) (t : Nat) (l : t≤s+1) (c : Bool) :
    Report (edit u b (s+1) d t c) (due (s+1) d-t) (b ^^ HeadBeacon.carry u ^^ c) := by
  rw [←pulse _ _ p]
  exact intervene _ _ _ _ _ _ l

theorem needed (k i s : Nat) (l : i<k) (p : 2^(k+1) ∣ s) :
    ∃v w : Word,v.length=i ∧ v.length+w.length+1=k ∧
      (Watched.alarm.eventually (install (v++false::w) b (s+1) d) ↔
      ¬Watched.alarm.eventually (install (v++true::w) b (s+1) d)) := by
  obtain ⟨v,w,a,r,h⟩ := HeadBeacon.essential k HeadBeacon.carry (HeadBeacon.odd k) i l
  have f (c : Bool) : (v++c::w).length=k := by simp;omega
  refine ⟨v,w,a,r,?_⟩
  rw [answer _ _ _ (by rwa [f]),answer _ _ _ (by rwa [f])]
  exact (show ∀x y z : Bool,x≠y → ((z ^^ x)=true ↔ ¬(z ^^ y)=true) by decide) _ _ _ h

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Vane
