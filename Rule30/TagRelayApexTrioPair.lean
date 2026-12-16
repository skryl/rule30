import Rule30.TagRelayApexTrioDeck

/-! Each entry packs a card number and a suffix length. Only two
endpoints need checking for a chosen cyclic rotation. -/

namespace Rule30.TagRelay.Apex.Trio
open HiddenTile.Holly.Home.Sixteen (Nibble)

set_option maxHeartbeats 10000000
set_option maxRecDepth 5000
set_option Elab.async false

private def pointers (merge : Bool) (a : Nibble) : Nat :=
  match merge,a.val with
  | false,0 => 0x04515b1861851870c915c08f0a310715a184105159080000
  | false,1 => 0x18e0c215814f1461a00c314514418f0c114e099040000080
  | false,2 => 0x04d18211d15308204114719f0e41500c40eb05a000040159
  | false,3 => 0x0ae1031040a10480550cf18a1250e604205600005a099105
  | false,4 => 0x11b08408e1550ca19210c19304a15211e0000560eb14e184
  | false,5 => 0x0d90c509d10a15d08306a0aa14808600011e0420c40c115a
  | false,6 => 0x10e1970ea11c1271541090d219c0000861520e615018f107
  | false,7 => 0x0d006b04410d04618918c18d00019c14804a1250e41440a3
  | false,8 => 0x04b11f0b106e08a04706300018d0d20aa19318a19f14508f
  | false,9 => 0x19b0d712f08518812400006318c10906a10c0cf1470c315c
  | false,10 => 0x04908d1830cb0540001240471891540831920550411a00c9
  | false,11 => 0x18b12309f10800005418808a04612715d0ca048082146187
  | false,12 => 0x19d0e905d0001080cb08506e10d11c10a1550a115314f185
  | false,13 => 0x0a20c600005d09f18312f0b10440ea09d08e10411d158186
  | false,14 => 0x0430000c60e912308d0d711f06b1970c50841031820c215b
  | false,_ => 0x0000430a219d18b04919b04b0d010e0d911b0ae04d18e045
  | true,0 => 0x3523564d124844a35030e4492c735335524e35150e38c000
  | true,1 => 0x34528426c39d1c23032851c11c034620339c1cf2020002ea
  | true,2 => 0x2412043cd4502ec2d31c321050740d2863044860002c2457
  | true,3 => 0x48839140f2d53942cb2884834892d65042cc0002ca4c4393
  | true,4 => 0x3431c53d735b3cf2c43894cc30b25d3c600024549f1cc367
  | true,5 => 0x1d12e520830545f2ed20530840424200050b5204463c3255
  | true,6 => 0x40c3251c93cc2d24853863df20f0001c744f25a31e4c628d
  | true,7 => 0x52c44d20b4e220d48d3112970002ce38442535f214200315
  | true,8 => 0x3603c746325e36839b1df00034435c2524dc48e1cd2013d8
  | true,9 => 0x1e120725420a40650a0004652664de44c30746c38344545e
  | true,10 => 0x4a22872a340e2500002171cb3422c91c42d44872c32113ce
  | true,11 => 0x2c825345d4dd00050f3c824f1e024930f4644a138f382293
  | true,12 => 0x2461c83260004cd3d01c630c38a3cb38722a2c54c73e02d1
  | true,13 => 0x2c63880001d330d24430a38b4cb2474c84485223c550d36d
  | true,14 => 0x1e300030651530944746040534b1d22062095212433c4256
  | true,_ => 0x00038544e2cd4842df20e48a3de31d3124104ab48c4c520c

private def pointer (m : Bool) (a b : Nibble) := (pointers m a >>> (12*b.val))%4096
def select (m : Bool) (a b : Nibble) : Index := ⟨pointer m a b/64%21,by omega⟩
def cut (m : Bool) (a b : Nibble) : Fin 51 := ⟨pointer m a b%64%51,by omega⟩

def Card.back (c : Card) (r : Fin 51) := binary r.val (c.bits/2^(50-r.val))
def Card.front (c : Card) (r : Fin 51) := c.first::binary (50-r.val) c.bits
def Card.loop (c : Card) (r : Fin 51) := c.back r++c.front r

private def matchesPair (m : Bool) (a b : Nibble) (c : Card) (r : Fin 51) : Bool :=
  let x := act (c.back r) a
  let y := act (c.back r) b
  c.merge==m && ((x==c.src && y==c.dst) || (!m && x==c.dst && y==c.src))

private theorem covers : ∀ m : Bool, ∀ a b : Nibble, a≠b →
    matchesPair m a b (deck (select m a b)) (cut m a b)=true := by
  decide +kernel

theorem Card.split (c : Card) (r : Fin 51) : c.front r++c.back r=c.body := by
  rw [Card.front,Card.back,Card.body,List.cons_append,←binary_append,
    Nat.sub_add_cancel (show r.val≤50 by omega)]

private theorem swapped (a b i : Nibble) : change false a b i=change false b a i := by
  by_cases h : i=a
  · subst i
    by_cases g : a=b <;> simp [change,g]
  by_cases g : i=b <;> simp [change,h,g]

private theorem valid (m : Bool) (a b : Nibble) (id : Index) (r : Fin 51)
    (h : matchesPair m a b (deck id) r=true) (i : Nibble) :
    act ((deck id).loop r) i=change m a b i := by
  apply rotate
  intro j
  change act ((deck id).front r++(deck id).back r) j=
    change m (act ((deck id).back r) a) (act ((deck id).back r) b) j
  rw [Card.split,deck_valid]
  simp only [matchesPair,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,
    Bool.not_eq_true] at h
  obtain ⟨e,h⟩ := h
  rw [e]
  rcases h with ⟨u,v⟩|⟨⟨g,u⟩,v⟩
  · rw [u,v]
  · have : m=false := by cases m <;> first | rfl | contradiction
    rw [this,u,v,swapped]

def slot (m : Bool) (a b : Nibble) : Script :=
  (deck (select m a b)).loop (cut m a b)

theorem length_slot (m : Bool) (a b : Nibble) : (slot m a b).length=51 := by
  simp only [slot,Card.loop,Card.back,Card.front,List.length_append,List.length_cons,
    length_binary]
  omega

private theorem equal_endpoints (m : Bool) (a i : Nibble) : change m a a i=i := by
  by_cases h : i=a <;> simp [change,h]

theorem neutral : ∀ m : Bool, ∀ a : Nibble, select m a a=0 ∧ cut m a a=0 := by
  decide +kernel

theorem on_slot (m : Bool) (a b i : Nibble) : act (slot m a b) i=change m a b i := by
  by_cases g : a=b
  · subst b
    rw [slot,(neutral m a).1,(neutral m a).2]
    have h : (deck 0).loop 0=(deck 0).body := rfl
    rw [h,deck_valid]
    change change false 0 0 i=_
    rw [equal_endpoints,equal_endpoints]
  exact valid m a b _ _ (covers m a b g) i

def drops : Script → Nat
  | [] => 0
  | c::cs => (if c=.drop then 1 else 0)+drops cs

theorem drops_append (p q : Script) : drops (p++q)=drops p+drops q := by
  induction p with
  | nil => simp [drops]
  | cons c p ih => simp [drops,ih,Nat.add_assoc]

private theorem drops_binary (k n : Nat) : drops (binary k n)=0 := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [binary,drops,ih,bit]
    split <;> rfl

theorem drops_slot (m : Bool) (a b : Nibble) :
    drops (slot m a b)=if a=b then 0 else m.toNat := by
  simp only [slot,Card.loop,drops_append,Card.back,Card.front,drops_binary,drops,
    deck_drop,Nat.add_zero,Nat.zero_add]
  by_cases e : a=b
  · subst b
    rw [(neutral m a).1,if_pos (show a=a by rfl)]
    rfl
  have h := covers m a b e
  simp only [matchesPair,Bool.and_eq_true,beq_iff_eq] at h
  rw [h.1,if_neg e]
  cases m <;> rfl

end Rule30.TagRelay.Apex.Trio
