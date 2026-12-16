import Rule30.TagRelayApexBusyRead
import Rule30.TagRelayApexRetryGateLand
import Rule30.TagRelayApexSustainFlight

/-! A single repeated command combines a real missed first 0110 with
the reissue of all fully erased later copies. The recoding permutes
only four of the silent control labels. -/
namespace Rule30.TagRelay.Apex.RetryGate
open HiddenTile.Holly.Home.Sixteen (Nibble)
open Sustain (Faults arriving)
open Rule30.Packet (Has)
open Rotor.Front.Pair.Compass.Siren (flag)
set_option maxHeartbeats 5000000

def loop : Sustain.Loop := ⟨Land.finish,6,by decide,by decide +kernel⟩
def code (i : Nibble) : Nibble := [0,1,2,7,4,5,6,8,15,9,10,11,12,13,14,3][i.val]!
def Prepared (x : Row) (i : Nibble) := loop.Prepared x (code i)
def visit : Nat := 17208

variable {x : Row} {i : Nibble}

theorem cost : loop.visit=visit := rfl

theorem labels (i : Nibble) (h : i∈Busy.labels) :
    code i∈Busy.labels ∧ (code i=5 ↔ i=5) ∧ Busy.data (code i)=Busy.data i ∧
    loop.position (code i) 1=code (Busy.move i) := by decide +revert +kernel

theorem translated (h : i∈Busy.seeds) (n : Nat) :
    loop.position (code i) n=code (Busy.position i n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Busy.next,←(labels _ (Busy.stays i (Busy.listed h) n)).2.2.2,←ih]
    rfl

theorem encoding : ∃e : Encoding,∀i : Nibble,i∈Busy.seeds →
    Prepared (e.row (Busy.input i)) i := by
  obtain ⟨e,h⟩ := loop.encoding (fun w => code (Busy.choose w))
  refine ⟨e,fun i a => ?_⟩
  have g := h (Busy.input i)
  have b : ∀j : Nibble,j∈Busy.seeds → Busy.choose (Busy.input j)=j :=
    by decide +kernel
  rwa [b _ a] at g

theorem origin (g : Prepared x i) (h : i∈Busy.seeds) (e : Faults) (n : Nat) :
    Prepared (loop.origin x e n) (Busy.position i n) := by
  have a := loop.boundary g e n
  rwa [translated h] at a

theorem gate (g : Prepared x i) (h : i∈Busy.seeds) (e : Faults) (n : Nat) :
    Has (loop.trial x e (visit*n+1683)) (-784) 4
      (if (Busy.current i n).tape.take 4=flag then 6 else
        if Busy.position i n=Busy.ordinary then 1 else 0) ∧
    loop.trial x e (visit*n+1683) (-785)=decide (Busy.position i n≠5) := by
  have b := labels _ (Busy.stays i (Busy.listed h) n)
  have q := Busy.packet (f:=loop.finish) (k:=loop.k)
    (loop.launch (origin g h e n)) b.1
  have a : Busy.data (code (Busy.position i n))=
      (if (Busy.current i n).tape.take 4=flag then 6 else
        if Busy.position i n=Busy.ordinary then 1 else 0) := by
    rw [b.2.2.1,Busy.data]
    by_cases m : (Busy.current i n).tape.take 4=flag
    · rw [if_pos ((Busy.mark h n).mp m),if_pos m]
    rw [if_neg (mt (Busy.mark h n).mpr m),if_neg m]
  rw [←cost,loop.before x e n (by decide),←a]
  constructor
  · intro j l
    have p := (show ∀v : Nibble,∀r : Fin 4,(Busy.data v).testBit r.val=
        (Busy.strip v).testBit (1+r.val) by decide +kernel) (code (Busy.position i n)) ⟨j,l⟩
    dsimp only at p
    rw [p,q (1+j) (by omega),show (-785:Int)+↑(1+j)= -784+↑j by omega]
  have p := (show ∀v : Nibble,(Busy.strip v).testBit 0=decide (v≠5)
      by decide +kernel) (code (Busy.position i n))
  simp only [ne_eq,b.2.1] at p
  exact (q 0 (by decide)).symm.trans p

theorem generated (g : Prepared x i) (h : i∈Busy.seeds) (e : Faults) (n : Nat) :
    Has (loop.generated x e n) (-877) 4 (if Busy.position i n=5 then 6 else 0) := by
  have a := loop.emission g e n
  simpa only [translated h,(labels _ (Busy.stays i (Busy.listed h) n)).2.1] using a

theorem received (g : Prepared x i) (h : i∈Busy.seeds) (e : Faults) (n : Nat) :
    Has (loop.trial x e (visit*n+2066)) (-877) 4 (Guardian.packet (Busy.position i n) (e n)) := by
  have a := loop.received g e n
  simpa only [translated h,Guardian.packet,(labels _ (Busy.stays i (Busy.listed h) n)).2.1] using a

theorem missed (g : Prepared x Busy.start) (e : Faults) :
    Has (loop.trial x e 53307) (-784) 4 6 ∧
    loop.trial x e 53307 (-785)=true ∧
    Has (loop.generated x e 3) (-877) 4 0 ∧
    Has (loop.trial x e 53690) (-877) 4 0 := by
  have a := gate g (by decide) e 3
  have b := generated g (by decide) e 3
  have c := received g (by decide) e 3
  rw [Busy.missed] at a b c
  exact ⟨a.1,a.2,b,c⟩

theorem attempts (g : Prepared x Busy.start) (e : Faults) (n : Nat) :
    Has (loop.trial x e (visit*(4+n)+1683)) (-784) 4 6 ∧
    loop.trial x e (visit*(4+n)+1683) (-785)=false ∧
    Has (loop.generated x e (4+n)) (-877) 4 6 ∧
    Has (loop.trial x e (visit*(4+n)+2066)) (-877) 4
      (if e (4+n)=.blank then 0 else if e (4+n)=.nick then 4 else 6) := by
  have a := gate g (by decide) e (4+n)
  have b := generated g (by decide) e (4+n)
  have c := received g (by decide) e (4+n)
  rw [Busy.train] at a b c
  have z := (Busy.mark (i:=Busy.start) (by decide) (4+n)).mpr (.inr (Busy.train n))
  unfold Busy.requested at z
  rw [if_pos z] at a
  exact ⟨a.1,a.2,b,c⟩

end Rule30.TagRelay.Apex.RetryGate
