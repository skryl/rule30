import Rule30.QuickLibraryLive
import Rule30.QuickMixerCode

/-!
A finite mixer program and its two-bank input stage use the same
2145-cell period on the left and a blank right tail for every delay,
truth table, program and input. For a cyclic continuation the left
period can depend on the compiled program, never on either operand or
the suffix.
-/
namespace Rule30.Quick.Seven.Library
open Decade (Rail packed)
open Jump (saved)
open Lifetime (Aligned Effect ground background)

def finish : List Mixer.Op → Wire
  | [] => Wire.of 54 Mixer.Op.clear.schedule
  | o::w => (Wire.of 54 o.schedule).thenDo (finish w)

theorem finish_run (p : List Mixer.Op) :
    (finish p).machine.run (ground 11)=Mixer.tape p := by
  induction p with
  | nil => rw [finish,Wire.of,Mixer.scan];rfl
  | cons o p ih =>
    simp only [finish,Wire.thenDo,Wire.of,FiniteDriver.Machine.combine,ih,Mixer.scan]
    rfl

theorem finish_time (p : List Mixer.Op) : (finish p).time=54*(p.length+1) := by
  induction p with
  | nil => rfl
  | cons o p ih =>
    simp only [finish,Wire.thenDo,Wire.of,ih,List.length_cons]
    omega

theorem latency (n : Nat) (f : Fin 16) : (program n f).time=time n := by
  simp only [program,Wire.thenDo,length,duration,time]
  rw [show hold.time=4 by rfl,show load.time=41 by rfl]
  omega

def margin (n m : Nat) :=
  let t := time n + 54*(m+1)
  16 + (429*(t/24)+286*(t%24))

theorem fixed (n : Nat) (f : Fin 16) (p : List Mixer.Op) :
    Aligned ((program n f).machine.run (Mixer.tape p)) (margin n p.length) := by
  let a := (program n f).thenDo (finish p)
  let t := time n + 54*(p.length+1)
  have h := (Lifetime.short.mul (t/24)).add (Mixer.solo.mul (t%24))
  have e : 24*(t/24)+1*(t%24)=a.time := by
    simp only [a,Wire.thenDo,latency,finish_time];unfold t;omega
  rw [e] at h
  have w := h _ _ (show Aligned (ground 11) 16 from fun _ => rfl) a.schedule 0
  rw [←a.scan] at w
  simp only [a,Wire.thenDo,FiniteDriver.Machine.combine,finish_run] at w
  exact w

def body (r : Rail) (w : List Bool) :=
  packed r (payload (w[0]?.getD false) (w[1]?.getD false) (saved (w.drop 2)))
def size (k : Nat) (w : List Bool) := k+69+(w.drop 2).length
def origin (k : Nat) : Int := 1-↑k

def encoding (r : Rail) (k : Nat) (l : Period) : Encoding where
  left := l
  right := ⟨[false],by decide⟩
  start _ := origin k
  data w := List.ofFn fun i : Fin (size k w) => body r w (origin k+↑i.val)

theorem layout {r : Rail} {k : Nat} {l : Period}
    (a : ∀ i, l.read i = r (i+k)) (w : List Bool) :
    (encoding r k l).row w=body r w := by
  funext i
  rw [Encoding.row]
  by_cases lo : i<origin k
  · rw [if_pos (show i<(encoding r k l).start w from lo)]
    let j := (origin k-i-1).toNat
    have e : (encoding r k l).left.read ((encoding r k l).start w-i-1).toNat =
        r (j+k) := a _
    rw [e,body,show i= -↑(j+k) by unfold j;unfold origin at *;omega,Decade.west]
  rw [if_neg (show ¬i<(encoding r k l).start w from lo)]
  have e : ((encoding r k l).data w).length=size k w := List.length_ofFn
  have s : (encoding r k l).start w=origin k := rfl
  dsimp only
  split
  · simp only [encoding,List.get_eq_getElem,List.getElem_ofFn]
    rw [show origin k+↑(i-origin k).toNat=i by omega]
  next h =>
    rw [e,s] at h
    let j := (i-69).toNat
    have t : (w.drop 2).length+1≤j := by unfold j;unfold size origin at h;omega
    rw [body,show i=69+↑j by unfold j;unfold size origin at h;omega,
      suffix,saved,(Watched.terminated _).2 j t]
    exact (show ∀ j, (⟨[false],by decide⟩ : Period).read j=false by intro y;simp [Period.read]) _

def wall : Period :=
  ⟨List.ofFn fun i : Fin 2145 => background i.val,by rw [List.length_ofFn];decide⟩

def code (n : Nat) (f : Fin 16) (p : List Mixer.Op) :=
  encoding ((program n f).machine.run (Mixer.tape p)) (margin n p.length) wall

theorem encoded (n : Nat) (f : Fin 16) (p : List Mixer.Op) (a b : Bool) (w : List Bool) :
    (code n f p).row (a::b::w)=init n f a b (saved w) (Mixer.tape p) := by
  have e (i : Nat) : wall.read i=((program n f).machine.run (Mixer.tape p)) (i + margin n p.length) := by
    rw [fixed]
    simp only [wall,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
    exact Lifetime.background_mod i
  rw [code,layout e]
  rfl

theorem once (n : Nat) (f : Fin 16) (a b : Bool) (w : List Bool) (t : Nat) :
    (Mixer.mark false).fires (run ((code n f [.emit]).row (a::b::w)) t) ↔
      t=161+8*n ∧ logic f a b=false := by
  rw [encoded]
  exact (transfer _ _ _ _ _ _).once _

theorem periodCode (m : FiniteDriver.Machine) :
    ∃ e : Encoding, ∀ a b : Bool, ∀ w : List Bool,
      e.row (a::b::w) = packed m.source (payload a b (saved w)) := by
  obtain ⟨k,d,q,_,y⟩ := m.periodic
  let l : Period := ⟨List.ofFn fun i : Fin d => m.source (i.val+k),by rw [List.length_ofFn];exact q⟩
  have s (i : Nat) : m.source (i%d+k)=m.source (i+k) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      by_cases h : i<d
      · rw [Nat.mod_eq_of_lt h]
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h),ih (i-d) (by omega),
        ←y (i-d+k) (by omega),show i-d+k+d=i+k by omega]
  have eq (i : Nat) : l.read i=m.source (i+k) := by
    simp only [l,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
    exact s i
  refine ⟨encoding m.source k l,?_⟩
  intro a b w
  rw [layout eq];rfl

theorem cyclic (n : Nat) (f : Fin 16) {p : Mixer.Tape} {m : Nat}
    (h : ∀ i, p (i+(m+1))=p i) :
    ∃ e : Encoding, ∀ (a b : Bool) (w : List Bool),
      let z := e.row (a::b::w)
      z=init n f a b (saved w) (Mixer.rail p m 0) ∧
        Result z n f a b (Mixer.rail p m 0) ∧ Online p z n := by
  obtain ⟨e,d⟩ := periodCode (Mixer.transmit (Mixer.cascade p 0 (m+1)) (program n f).machine)
  refine ⟨e,?_⟩
  intro a b w
  dsimp only
  rw [d,Mixer.pipe]
  have s := transfer n f a b (saved w) (Mixer.rail p m 0)
  exact ⟨rfl,s,s.online (Mixer.wired h)⟩

theorem alarm (n : Nat) (f : Fin 16) :
    ∃ e : Encoding, ∀ (a b : Bool) (w : List Bool),
      let z := e.row (a::b::w)
      Result z n f a b (Mixer.rail Mixer.watch 1 0) ∧
        (∀ t, (Mixer.mark false).fires (run z t) ↔
          ∃ k, t=215+8*n+108*k ∧ triggered z n k (logic f a b)) := by
  obtain ⟨e,h⟩ := cyclic n f (m:=1) Mixer.period
  exact ⟨e,fun a b w =>
    ⟨(h a b w).2.1,(h a b w).2.1.alarm (Mixer.wired (n:=1) Mixer.period)⟩⟩

end Rule30.Quick.Seven.Library

namespace Rule30.Quick.Seven.Library

/-!
A single encoding for all finite programs. The delay is unary (n ones
then a zero), then come four truth table entries, the mixer packet,
the two operands and the arbitrary saved suffix.
-/
structure Bundle where
  wait : Nat
  gate : Fin 16
  ops : List Mixer.Op
  bits : List Bool

def tableBits (f : Fin 16) :=
  [f.val.testBit 0,f.val.testBit 1,f.val.testBit 2,f.val.testBit 3]

def assemble (a b c d : Bool) : Fin 16 :=
  ⟨a.toNat+2*b.toNat+4*c.toNat+8*d.toNat,by
    cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

def parse : List Bool → Bundle
  | true::w => let v := parse w; {v with wait:=v.wait+1}
  | false::a::b::c::d::w => ⟨0,assemble a b c d,(Mixer.parse w).1,(Mixer.parse w).2⟩
  | _ => ⟨0,0,[],[]⟩

def packet (n : Nat) (f : Fin 16) (p : List Mixer.Op) (w : List Bool) :=
  List.replicate n true ++ false::(tableBits f ++ Mixer.packet p w)

theorem decode (n : Nat) (f : Fin 16) (p : List Mixer.Op) (w : List Bool) :
    parse (packet n f p w)=⟨n,f,p,w⟩ := by
  induction n with
  | zero =>
    have e : ∀ g : Fin 16, assemble (g.val.testBit 0) (g.val.testBit 1)
        (g.val.testBit 2) (g.val.testBit 3)=g := by decide +kernel
    simp only [packet,List.replicate_zero,List.nil_append,tableBits,List.cons_append,parse,
      e,Mixer.decode]
  | succ n ih =>
    rw [show packet (n+1) f p w=true::packet n f p w by
      simp only [packet,List.replicate_succ,List.cons_append],parse,ih]

def codebook : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := let u := parse w; (code u.wait u.gate u.ops).start u.bits
  data w := let u := parse w; (code u.wait u.gate u.ops).data u.bits

theorem compile (n : Nat) (f : Fin 16) (p : List Mixer.Op) (a b : Bool) (w : List Bool) :
    let u := packet n f p (a::b::w)
    let z := codebook.row u
    z=init n f a b (Jump.saved w) (Mixer.tape p) ∧
    Result z n f a b (Mixer.tape p) ∧
    (codebook.data u).length=margin n p.length+69+w.length := by
  have e : codebook.row (packet n f p (a::b::w))=(code n f p).row (a::b::w) := by
    funext i
    have s : codebook.start (packet n f p (a::b::w))=(code n f p).start (a::b::w) := by
      simp only [codebook,decode]
    have d : codebook.data (packet n f p (a::b::w))=(code n f p).data (a::b::w) := by
      simp only [codebook,decode]
    rw [Encoding.row,Encoding.row,s,d]
    rfl
  dsimp only
  rw [e,encoded]
  refine ⟨rfl,transfer _ _ _ _ _ _,?_⟩
  simp only [codebook,decode,code,encoding,List.length_ofFn]
  rfl

end Rule30.Quick.Seven.Library
